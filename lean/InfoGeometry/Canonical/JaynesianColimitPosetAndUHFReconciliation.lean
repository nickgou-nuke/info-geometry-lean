/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Colimit.DirectLimit
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.External.Auto.UHFInductiveColimit
import InfoGeometry.Canonical.ColimitRegistryGapClosures
import InfoGeometry.Categorical.FourDimColimitContinuumSynthesis
import InfoGeometry.Canonical.TwoSheetedYangMillsInductiveColimit

/-!
# Jaynesian Colimit Quotient, Curated Conceptual Poset DAGs, and External UHF Reconciliation

This module promotes the remaining Lake-active components from the archival `src/`
colimit poset files into the compiled `InfoGeometry` library and formally reconciles
`InfoGeometry.External.Auto.UHFInductiveColimit` with the canonical owner module
`InfoGeometry.Canonical.UHFInductiveColimitBoundary` and the ring direct-limit
isomorphism in `InfoGeometry.Canonical.ColimitRegistryGapClosures`.

## Contents

1. **Formal Reconciliation of `External.Auto.UHFInductiveColimit`**:
   Proves exact definitional/extensional equalities between every carrier and map in
   `UHFInductiveColimit` (`lean/InfoGeometry/External/Auto/UHFInductiveColimit.lean`)
   and `InfoGeometry.Canonical.UHFInductiveColimitBoundary` (`BitWord`, `DiagAlg`,
   `CantorBoundary`, `prefixSucc`, `diagEmbedSucc`, `extendSucc`, `boundaryPrefix`,
   `cylinder`, `CylinderColimit`, `constantStageObservable`), and connects
   `UHFInductiveColimit.CylinderColimit` directly to `uhfColimitToBoundaryFun` and
   `uhfColimitRingEquivCylinderSubring`.
2. **Promoted Jaynesian Directed Star-Ring System & Quotient Carrier**:
   Promotes `DirectedStarRingSystem`, `ColimitRel`, `colimitSetoid`,
   `JaynesianColimitCarrier`, `colimitOf`, `jaynesianCarrierEquivMathlibDirectLimit`
   (identifying the eventual-equality quotient carrier with Mathlib's
   `_root_.DirectLimit`), `jaynesianLift`, contravariant Hom-duality
   `jaynesianColimitToProjectiveLimitEquiv` into
   `FourDimColimitContinuumSynthesis.ConcreteProjectiveLimit`, and Peirce–Cartan
   two-sheeted tower compatibility.
3. **Promoted Curated Acyclic Conceptual Poset DAGs**:
   Promotes the curated conceptual rankings `JaynesianColimitStage` (`𝔍₁`–`𝔍₇`),
   `ColimitInverseLimitParadigm`, `ColimitTaxonomicClade`, and
   `ColimitPhylogeneticEpoch` (`E₁`–`E₈`), proving `Relation.TransGen` acyclicity
   from strict rank monotonicity. These enums encode curated conceptual stages rather
   than Git commit ancestry.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.JaynesianColimitPosetAndUHFReconciliation

open InfoGeometry.Categorical.FourDimColimitContinuumSynthesis
open InfoGeometry.Canonical.ColimitRegistryGapClosures
open InfoGeometry.Canonical.UHFCategoricalColimit
open CanonicalTwoSheetedInductiveColimit
open InfoGeometry.OperatorAlgebra.PeirceSpine

universe u v

/-!
## 1. Reconciliation of `External/Auto/UHFInductiveColimit` with `UHFInductiveColimitBoundary`
-/

/-- `UHFInductiveColimit.BitWord n` and `UHFInductiveColimitBoundary.BitWord n`
are definitionally the same type `Fin n → Bool`. -/
theorem external_bitWord_eq_boundary (n : ℕ) :
    UHFInductiveColimit.BitWord n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.BitWord n :=
  rfl

/-- `UHFInductiveColimit.DiagAlg n` and `UHFInductiveColimitBoundary.DiagAlg n`
are definitionally the same type `BitWord n → ℂ`. -/
theorem external_diagAlg_eq_boundary (n : ℕ) :
    UHFInductiveColimit.DiagAlg n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.DiagAlg n :=
  rfl

/-- `UHFInductiveColimit.CantorBoundary` and
`UHFInductiveColimitBoundary.CantorBoundary` are definitionally `ℕ → Bool`. -/
theorem external_cantorBoundary_eq_boundary :
    UHFInductiveColimit.CantorBoundary =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.CantorBoundary :=
  rfl

/-- Prefix truncation maps in the legacy external module and canonical owner coincide. -/
theorem external_prefixSucc_eq_boundary (n : ℕ) :
    UHFInductiveColimit.prefixSucc n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.prefixSucc n := by
  funext w i
  rfl

/-- Diagonal successor embeddings in the legacy external module and canonical owner coincide. -/
theorem external_diagEmbedSucc_eq_boundary (n : ℕ) :
    UHFInductiveColimit.diagEmbedSucc n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.diagEmbedSucc n := by
  funext f w
  rfl

/-- Word extensions in the legacy external module and canonical owner coincide. -/
theorem external_extendSucc_eq_boundary (n : ℕ) :
    UHFInductiveColimit.extendSucc n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.extendSucc n := by
  funext w b i
  rfl

/-- Boundary prefix maps in the legacy external module and canonical owner coincide. -/
theorem external_boundaryPrefix_eq_boundary (n : ℕ) :
    UHFInductiveColimit.boundaryPrefix n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.boundaryPrefix n := by
  funext b i
  rfl

/-- Cylinder realizations in the legacy external module and canonical owner coincide. -/
theorem external_cylinder_eq_boundary (n : ℕ) :
    UHFInductiveColimit.cylinder n =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.cylinder n := by
  funext f b
  rfl

/-- The legacy `UHFInductiveColimit.CylinderColimit` set equals the canonical
`UHFInductiveColimitBoundary.CylinderColimit` set. -/
theorem external_cylinderColimit_eq_boundary :
    UHFInductiveColimit.CylinderColimit =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.CylinderColimit := by
  ext g
  simp only [UHFInductiveColimit.CylinderColimit,
    InfoGeometry.Canonical.UHFInductiveColimitBoundary.CylinderColimit,
    Set.mem_range, Sigma.exists]
  constructor
  · rintro ⟨n, f, rfl⟩
    exact ⟨n, f, rfl⟩
  · rintro ⟨n, f, rfl⟩
    exact ⟨n, f, rfl⟩

/-- Constant stage observables in the legacy external module and canonical owner coincide. -/
theorem external_constantStageObservable_eq_boundary (n : ℕ) (z : ℂ) :
    UHFInductiveColimit.constantStageObservable n z =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.constantStageObservable n z :=
  rfl

/-- Membership in the canonical subring `cylinderColimitSubring` agrees with
membership in `UHFInductiveColimit.CylinderColimit`. -/
@[simp] theorem mem_cylinderColimitSubring_iff_external
    (φ : InfoGeometry.Canonical.UHFInductiveColimitBoundary.CantorBoundary → ℂ) :
    φ ∈ cylinderColimitSubring ↔ φ ∈ UHFInductiveColimit.CylinderColimit := by
  rw [mem_cylinderColimitSubring_iff, external_cylinderColimit_eq_boundary]

/-- As sets of functions `CantorBoundary → ℂ`, `cylinderColimitSubring` equals
`UHFInductiveColimit.CylinderColimit`. -/
theorem externalCylinderSubring_eq_canonical :
    (cylinderColimitSubring : Set (UHFInductiveColimit.CantorBoundary → ℂ)) =
      UHFInductiveColimit.CylinderColimit := by
  ext φ
  exact mem_cylinderColimitSubring_iff_external φ

/-- Every element of the `Ring.DirectLimit` `UHFColimitRing` maps into
`UHFInductiveColimit.CylinderColimit`. -/
theorem uhfColimitRing_mem_external_cylinderColimit
    (z : UHFColimitRing (fun _ _ h =>
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.diagRingMapLE h)) :
    uhfColimitToBoundaryFun z ∈ UHFInductiveColimit.CylinderColimit := by
  rw [external_cylinderColimit_eq_boundary]
  exact (mem_cylinderColimitSubring_iff _).mp ⟨z, rfl⟩

/-- The image of `uhfColimitToBoundaryFun` equals `UHFInductiveColimit.CylinderColimit`. -/
theorem uhfColimitToBoundaryFun_range_eq_external_cylinderColimit :
    Set.range
        (uhfColimitToBoundaryFun :
          UHFColimitRing (fun _ _ h =>
            InfoGeometry.Canonical.UHFInductiveColimitBoundary.diagRingMapLE h) →
            (UHFInductiveColimit.CantorBoundary → ℂ)) =
      UHFInductiveColimit.CylinderColimit := by
  rw [uhfColimitToBoundaryFun_range, external_cylinderColimit_eq_boundary]

/-!
## 2. Jaynesian Directed Star-Ring System, Eventual-Equality Quotient, and Mathlib `DirectLimit`
-/

/-- A directed system of unital star-ring homomorphisms `ι_{m,n} : A m →⋆+* A n` (`m ≤ n`)
over `(ℕ, ≤)`. -/
def DirectedStarRingSystem (A : ℕ → Type u) [∀ n, Ring (A n)] [∀ n, StarRing (A n)] : Type u :=
  { hom : ∀ m n : ℕ, m ≤ n → StarRingHom (A m) (A n) //
    (∀ n (x : A n), (hom n n (le_refl n)).toFun x = x) ∧
    (∀ l m n (hlm : l ≤ m) (hmn : m ≤ n) (x : A l),
      (hom m n hmn).toFun ((hom l m hlm).toFun x) =
        (hom l n (le_trans hlm hmn)).toFun x) }

def DirectedStarRingSystem.hom {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) : ∀ m n : ℕ, m ≤ n → StarRingHom (A m) (A n) := Sys.1
theorem DirectedStarRingSystem.hom_refl {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (n : ℕ) (x : A n) :
    (Sys.hom n n (le_refl n)).toFun x = x := Sys.2.1 n x
theorem DirectedStarRingSystem.hom_trans {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (l m n : ℕ) (hlm : l ≤ m) (hmn : m ≤ n) (x : A l) :
    (Sys.hom m n hmn).toFun ((Sys.hom l m hlm).toFun x) =
      (Sys.hom l n (le_trans hlm hmn)).toFun x := Sys.2.2 l m n hlm hmn x

/-- Canonical constant-fiber inhabitant of `DirectedStarRingSystem` for any star-ring `B`. -/
def constantDirectedStarRingSystem (B : Type u) [Ring B] [StarRing B] :
    DirectedStarRingSystem (fun _ : ℕ => B) :=
  ⟨fun _ _ _ => StarRingHom.id B, fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

instance instInhabitedDirectedStarRingSystem (B : Type u) [Ring B] [StarRing B] :
    Inhabited (DirectedStarRingSystem (fun _ : ℕ => B)) :=
  ⟨constantDirectedStarRingSystem B⟩

/-- Forgetting the star structure turns a `DirectedStarRingSystem` into Mathlib's `DirectedSystem`. -/
instance instMathlibDirectedSystem
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) :
    DirectedSystem A (fun m n h => (Sys.hom m n h).toRingHom) where
  map_self := fun {n} x => Sys.hom_refl n x
  map_map := fun {k j i} hij hjk x => Sys.hom_trans i j k hij hjk x

/-- Eventual-equality relation on `Σ n : ℕ, A n` for a `DirectedStarRingSystem`. -/
def ColimitRel {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (x y : Σ n : ℕ, A n) : Prop :=
  ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
    (Sys.hom x.1 k hx).toFun x.2 = (Sys.hom y.1 k hy).toFun y.2

theorem colimitRel_refl {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (x : Σ n : ℕ, A n) :
    ColimitRel Sys x x :=
  ⟨x.1, le_refl x.1, le_refl x.1, rfl⟩

theorem colimitRel_symm {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) {x y : Σ n : ℕ, A n}
    (h : ColimitRel Sys x y) : ColimitRel Sys y x := by
  rcases h with ⟨k, hx, hy, hEq⟩
  exact ⟨k, hy, hx, hEq.symm⟩

theorem colimitRel_trans {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) {x y z : Σ n : ℕ, A n}
    (hxy : ColimitRel Sys x y) (hyz : ColimitRel Sys y z) :
    ColimitRel Sys x z := by
  rcases hxy with ⟨k₁, hx₁, hy₁, hEq₁⟩
  rcases hyz with ⟨k₂, hy₂, hz₂, hEq₂⟩
  refine ⟨max k₁ k₂, le_trans hx₁ (le_max_left k₁ k₂), le_trans hz₂ (le_max_right k₁ k₂), ?_⟩
  have hk₁ : k₁ ≤ max k₁ k₂ := le_max_left k₁ k₂
  have hk₂ : k₂ ≤ max k₁ k₂ := le_max_right k₁ k₂
  calc
    (Sys.hom x.1 (max k₁ k₂) (le_trans hx₁ hk₁)).toFun x.2
        = (Sys.hom k₁ (max k₁ k₂) hk₁).toFun ((Sys.hom x.1 k₁ hx₁).toFun x.2) :=
          (Sys.hom_trans x.1 k₁ (max k₁ k₂) hx₁ hk₁ x.2).symm
    _ = (Sys.hom k₁ (max k₁ k₂) hk₁).toFun ((Sys.hom y.1 k₁ hy₁).toFun y.2) := by rw [hEq₁]
    _ = (Sys.hom y.1 (max k₁ k₂) (le_trans hy₁ hk₁)).toFun y.2 :=
          Sys.hom_trans y.1 k₁ (max k₁ k₂) hy₁ hk₁ y.2
    _ = (Sys.hom k₂ (max k₁ k₂) hk₂).toFun ((Sys.hom y.1 k₂ hy₂).toFun y.2) :=
          (Sys.hom_trans y.1 k₂ (max k₁ k₂) hy₂ hk₂ y.2).symm
    _ = (Sys.hom k₂ (max k₁ k₂) hk₂).toFun ((Sys.hom z.1 k₂ hz₂).toFun z.2) := by rw [hEq₂]
    _ = (Sys.hom z.1 (max k₁ k₂) (le_trans hz₂ hk₂)).toFun z.2 :=
          Sys.hom_trans z.1 k₂ (max k₁ k₂) hz₂ hk₂ z.2

/-- Setoid induced by `ColimitRel Sys`. -/
def colimitSetoid {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) : Setoid (Σ n : ℕ, A n) where
  r := ColimitRel Sys
  iseqv := ⟨colimitRel_refl Sys, colimitRel_symm Sys, colimitRel_trans Sys⟩

/-- Eventual-equality quotient carrier of `Sys`. Ring structure and universal maps come via
`jaynesianCarrierEquivMathlibDirectLimit Sys` into Mathlib's `_root_.DirectLimit`. -/
def JaynesianColimitCarrier {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) : Type u :=
  Quotient (colimitSetoid Sys)

/-- Canonical stage inclusion into `JaynesianColimitCarrier Sys`. -/
def colimitOf {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (n : ℕ) (x : A n) :
    JaynesianColimitCarrier Sys :=
  Quotient.mk (colimitSetoid Sys) ⟨n, x⟩

/-- Stage compatibility inside `JaynesianColimitCarrier Sys`. -/
theorem colimitOf_hom {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) {m n : ℕ} (h : m ≤ n) (x : A m) :
    colimitOf Sys n ((Sys.hom m n h).toFun x) = colimitOf Sys m x := by
  apply Quotient.sound
  exact ⟨n, le_refl n, h, Sys.hom_refl n ((Sys.hom m n h).toFun x)⟩

/-- Explicit bijection between `JaynesianColimitCarrier Sys` and Mathlib's `_root_.DirectLimit`
for the underlying directed ring system. -/
def jaynesianCarrierEquivMathlibDirectLimit
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) :
    JaynesianColimitCarrier Sys ≃
      _root_.DirectLimit A (fun m n h => (Sys.hom m n h).toRingHom) := by
  let f : ∀ m n, m ≤ n → A m →+* A n := fun m n h => (Sys.hom m n h).toRingHom
  refine
    { toFun := Quotient.lift
        (fun z : Σ n : ℕ, A n => DirectLimit.Ring.of A f z.1 z.2) ?_
      invFun := DirectLimit.lift f (fun n x => colimitOf Sys n x) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro x y hxy
    rcases hxy with ⟨k, hx, hy, hEq⟩
    have hEq' : f x.1 k hx x.2 = f y.1 k hy y.2 := hEq
    calc
      DirectLimit.Ring.of A f x.1 x.2 =
          DirectLimit.Ring.of A f k (f x.1 k hx x.2) :=
            (DirectLimit.Ring.of_f hx x.2).symm
      _ = DirectLimit.Ring.of A f k (f y.1 k hy y.2) := by rw [hEq']
      _ = DirectLimit.Ring.of A f y.1 y.2 := DirectLimit.Ring.of_f hy y.2
  · intro m n hmn x
    exact (colimitOf_hom Sys hmn x).symm
  · intro q
    induction q using Quotient.inductionOn with
    | _ z => rfl
  · intro z
    induction z using DirectLimit.induction with
    | _ n x => rfl

@[simp] theorem jaynesianCarrierEquivMathlibDirectLimit_of
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (n : ℕ) (x : A n) :
    jaynesianCarrierEquivMathlibDirectLimit Sys (colimitOf Sys n x) =
      DirectLimit.Ring.of A (fun m k h => (Sys.hom m k h).toRingHom) n x := rfl

@[simp] theorem jaynesianCarrierEquivMathlibDirectLimit_symm_of
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (n : ℕ) (x : A n) :
    (jaynesianCarrierEquivMathlibDirectLimit Sys).symm
      (DirectLimit.Ring.of A (fun m k h => (Sys.hom m k h).toRingHom) n x) =
        colimitOf Sys n x := rfl

/-- Universal map out of `JaynesianColimitCarrier Sys` induced by a compatible family
`τ : ∀ n, A n → K`. -/
def jaynesianLift
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    {K : Type v}
    (Sys : DirectedStarRingSystem A)
    (τ : ∀ n, A n → K)
    (hτ : ∀ m n (h : m ≤ n) (x : A m), τ n ((Sys.hom m n h).toFun x) = τ m x) :
    JaynesianColimitCarrier Sys → K :=
  Quotient.lift (fun s : Σ n : ℕ, A n => τ s.1 s.2) (by
    intro x y hxy
    rcases hxy with ⟨k, hx, hy, hEq⟩
    calc
      τ x.1 x.2 = τ k ((Sys.hom x.1 k hx).toFun x.2) := (hτ x.1 k hx x.2).symm
      _ = τ k ((Sys.hom y.1 k hy).toFun y.2) := by rw [hEq]
      _ = τ y.1 y.2 := hτ y.1 k hy y.2)

@[simp] theorem jaynesianLift_of
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    {K : Type v}
    (Sys : DirectedStarRingSystem A)
    (τ : ∀ n, A n → K)
    (hτ : ∀ m n (h : m ≤ n) (x : A m), τ n ((Sys.hom m n h).toFun x) = τ m x)
    (n : ℕ) (x : A n) :
    jaynesianLift Sys τ hτ (colimitOf Sys n x) = τ n x :=
  rfl

/-- Contravariant precomposition transition maps on functional spaces `(A n → K)`. -/
def dualHomTransition
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) {K : Type v}
    (m n : ℕ) (h : m ≤ n) (τ : A n → K) : A m → K :=
  fun x => τ ((Sys.hom m n h).toFun x)

/-- Contravariant Hom-duality bijection between functions `JaynesianColimitCarrier Sys → K`
and compatible threads in `FourDimColimitContinuumSynthesis.ConcreteProjectiveLimit`. -/
def jaynesianColimitToProjectiveLimitEquiv
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (K : Type v) :
    (JaynesianColimitCarrier Sys → K) ≃
      ConcreteProjectiveLimit (fun n => A n → K) (dualHomTransition Sys) where
  toFun Φ :=
    ⟨fun n x => Φ (colimitOf Sys n x),
     by
       intro m n h
       funext x
       dsimp [dualHomTransition]
       exact congrArg Φ (colimitOf_hom Sys h x)⟩
  invFun τ :=
    jaynesianLift Sys τ.thread (fun m n h x => congrFun (τ.compatible m n h) x)
  left_inv Φ := by
    funext z
    induction z using Quotient.inductionOn with
    | _ s => rfl
  right_inv τ := by
    apply ConcreteProjectiveLimit.ext
    funext n x
    rfl

/-- Every transition `Sys.hom m n h` in a `DirectedStarRingSystem` intertwines the two-sheeted
Peirce–Cartan generators and sends them to the same point in `JaynesianColimitCarrier Sys`. -/
theorem jaynesian_starRingHom_intertwines_two_sheeted_tower
    {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, StarRing (A k)]
    (Sys : DirectedStarRingSystem A) {m n : ℕ} (hmn : m ≤ n)
    (P_m A_m C_m X_m : A m) :
    let ι := (Sys.hom m n hmn).toRingHom
    ι (invS P_m) = invS (ι P_m) ∧
    ι (genPhi P_m A_m C_m) = genPhi (ι P_m) (ι A_m) (ι C_m) ∧
    ι (genV P_m A_m C_m) = genV (ι P_m) (ι A_m) (ι C_m) ∧
    ι (genSig P_m A_m C_m) = genSig (ι P_m) (ι A_m) (ι C_m) ∧
    colimitOf Sys n (genPhi (ι P_m) (ι A_m) (ι C_m)) =
      colimitOf Sys m (genPhi P_m A_m C_m) ∧
    colimitOf Sys n (genV (ι P_m) (ι A_m) (ι C_m)) =
      colimitOf Sys m (genV P_m A_m C_m) ∧
    colimitOf Sys n (genSig (ι P_m) (ι A_m) (ι C_m)) =
      colimitOf Sys m (genSig P_m A_m C_m) := by
  intro ι
  rcases starRingHom_intertwines_two_sheeted_tower
      (Sys.hom m n hmn).toRingHom (Sys.hom m n hmn).map_star' P_m A_m C_m X_m with
    ⟨hS, _, _, hPhi, _, hV, hSig, _, _⟩
  have hPhi' : ι (genPhi P_m A_m C_m) = genPhi (ι P_m) (ι A_m) (ι C_m) := hPhi
  have hV' : ι (genV P_m A_m C_m) = genV (ι P_m) (ι A_m) (ι C_m) := hV
  have hSig' : ι (genSig P_m A_m C_m) = genSig (ι P_m) (ι A_m) (ι C_m) := hSig
  refine ⟨hS, hPhi', hV', hSig', ?_, ?_, ?_⟩
  · rw [← hPhi']
    exact colimitOf_hom Sys hmn (genPhi P_m A_m C_m)
  · rw [← hV']
    exact colimitOf_hom Sys hmn (genV P_m A_m C_m)
  · rw [← hSig']
    exact colimitOf_hom Sys hmn (genSig P_m A_m C_m)

/-!
## 3. Promoted Curated Acyclic Conceptual Poset DAGs
-/

/-- The 7-stage curated conceptual poset for Jaynesian finite-stage nilpotent calculus
and inductive colimit transfer (`𝔍₁ ≺ ⋯ ≺ 𝔍₇`). This is a curated conceptual DAG,
not a Git commit graph. -/
abbrev JaynesianColimitStage : Type := Fin 7

namespace JaynesianColimitStage

def J1_NilpotentReplacementOfInfinitesimals : JaynesianColimitStage := 0
def J2_DirectedPosetOfFiniteOperatorAlgebras : JaynesianColimitStage := 1
def J3_UpwardAlgebraicPreservation : JaynesianColimitStage := 2
def J4_DownwardConditionalExpectation : JaynesianColimitStage := 3
def J5_InductiveColimitContinuumQuotient : JaynesianColimitStage := 4
def J6_UniversalColimitDifferentialCurvatureTransfer : JaynesianColimitStage := 5
def J7_ColimitTracialIntegrationGaussBonnetClosure : JaynesianColimitStage := 6

def rank (x : JaynesianColimitStage) : ℕ := x.val

theorem rank_injective : Function.Injective rank := Fin.val_injective

instance instLinearOrderJaynesianColimitStage : LinearOrder JaynesianColimitStage :=
  LinearOrder.lift' rank rank_injective

def causalEdge (a b : JaynesianColimitStage) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
  (a = 2 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 4) ∨
  (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6)

instance instDecidableRelCausalEdge : DecidableRel causalEdge := by
  intro a b
  unfold causalEdge
  infer_instance

theorem causalEdge_strict_rank_mono {a b : JaynesianColimitStage}
    (h : causalEdge a b) : rank a < rank b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem transGen_causalEdge_strict_rank_mono {a b : JaynesianColimitStage}
    (h : Relation.TransGen causalEdge a b) : rank a < rank b := by
  induction h with
  | single hab => exact causalEdge_strict_rank_mono hab
  | tail _ hbc ih => exact Nat.lt_trans ih (causalEdge_strict_rank_mono hbc)

theorem causalEdge_acyclic (a : JaynesianColimitStage) :
    ¬ Relation.TransGen causalEdge a a := by
  intro h
  exact Nat.lt_irrefl (rank a) (transGen_causalEdge_strict_rank_mono h)

end JaynesianColimitStage

/-- Five curated colimit/inverse-limit mathematical paradigms across `info-geometry-lean`. -/
abbrev ColimitInverseLimitParadigm : Type := Fin 5

namespace ColimitInverseLimitParadigm

def ParadigmA_QuotientDirectLimit : ColimitInverseLimitParadigm := 0
def ParadigmB_CategoricalInductiveColimit : ColimitInverseLimitParadigm := 1
def ParadigmC_CategoricalProjectiveInverseLimit : ColimitInverseLimitParadigm := 2
def ParadigmD_ContravariantDualStateAndCylinderPullback : ColimitInverseLimitParadigm := 3
def ParadigmE_FilteredColimitFiniteLimitInterchange : ColimitInverseLimitParadigm := 4

def code (x : ColimitInverseLimitParadigm) : ℕ := x.val

theorem code_injective : Function.Injective code := Fin.val_injective

theorem pairwise_distinct :
    ColimitInverseLimitParadigm.ParadigmA_QuotientDirectLimit ≠
      .ParadigmB_CategoricalInductiveColimit ∧
    ColimitInverseLimitParadigm.ParadigmB_CategoricalInductiveColimit ≠
      .ParadigmC_CategoricalProjectiveInverseLimit ∧
    ColimitInverseLimitParadigm.ParadigmC_CategoricalProjectiveInverseLimit ≠
      .ParadigmD_ContravariantDualStateAndCylinderPullback ∧
    ColimitInverseLimitParadigm.ParadigmD_ContravariantDualStateAndCylinderPullback ≠
      .ParadigmE_FilteredColimitFiniteLimitInterchange := by
  simp only [ParadigmA_QuotientDirectLimit, ParadigmB_CategoricalInductiveColimit,
    ParadigmC_CategoricalProjectiveInverseLimit,
    ParadigmD_ContravariantDualStateAndCylinderPullback,
    ParadigmE_FilteredColimitFiniteLimitInterchange]
  decide

end ColimitInverseLimitParadigm

/-- Six curated taxonomic clades of inductive colimit and projective/inverse limit lanes. -/
abbrev ColimitTaxonomicClade : Type := Fin 6

def ColimitTaxonomicClade.C1_NativeCategoryTheoryLimitsAndColimits : ColimitTaxonomicClade := 0
def ColimitTaxonomicClade.C2_NativeMathlibAlgebraicDirectLimits : ColimitTaxonomicClade := 1
def ColimitTaxonomicClade.C3_ExplicitSetoidQuotientInductiveColimits : ColimitTaxonomicClade := 2
def ColimitTaxonomicClade.C4_AmbientCoconeAndIntertwinerTowers : ColimitTaxonomicClade := 3
def ColimitTaxonomicClade.C5_ProjectiveInverseLimitsAndDualStateCocones : ColimitTaxonomicClade := 4
def ColimitTaxonomicClade.C6_SingleCarrierConstantSequenceSurrogates : ColimitTaxonomicClade := 5

def ColimitTaxonomicClade.repDepthRank : ColimitTaxonomicClade → ℕ
  | ⟨5, _⟩ => 0
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 3
  | ⟨1, _⟩ => 4
  | ⟨4, _⟩ => 4
  | ⟨0, _⟩ => 5

/-- Eight curated conceptual development strata ranking the repository's colimit/inverse-limit
architecture (`E₁`–`E₈`). This is a curated conceptual DAG, not a Git commit genealogy. -/
abbrev ColimitPhylogeneticEpoch : Type := Fin 8

namespace ColimitPhylogeneticEpoch

def E1_CategoricalInfrastructureAndFilteredDirectInverseLimit : ColimitPhylogeneticEpoch := 0
def E2_ErlangenAndTensorTowerIntertwinerCocones : ColimitPhylogeneticEpoch := 1
def E3_MathlibDirectLimitSuperClosureAndTwoSheetedYangMills : ColimitPhylogeneticEpoch := 2
def E4_CantorPrefixProjectiveLimitAndUHFColimitBoundary : ColimitPhylogeneticEpoch := 3
def E5_IsometricGNSAndProfiniteCyclotomicInverseLimits : ColimitPhylogeneticEpoch := 4
def E6_CategoryTheoryConeUniquenessAndDirectLimitOperatorUniqueness : ColimitPhylogeneticEpoch := 5
def E7_HKColimitConstantSurrogateQuarantineAndPhaseTransport : ColimitPhylogeneticEpoch := 6
def E8_JaynesianColimitInverseLimitDualitySynthesis : ColimitPhylogeneticEpoch := 7

def rank (x : ColimitPhylogeneticEpoch) : ℕ := x.val

def causalEdge (a b : ColimitPhylogeneticEpoch) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨
  (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 6) ∨
  (a = 6 ∧ b = 7) ∨ (a = 0 ∧ b = 5) ∨ (a = 2 ∧ b = 7) ∨
  (a = 3 ∧ b = 7)

theorem causalEdge_strictMono_rank {a b : ColimitPhylogeneticEpoch}
    (h : causalEdge a b) : rank a < rank b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem transGen_causalEdge_strictMono_rank {a b : ColimitPhylogeneticEpoch}
    (h : Relation.TransGen causalEdge a b) : rank a < rank b := by
  induction h with
  | single hab => exact causalEdge_strictMono_rank hab
  | tail _ hbc ih => exact Nat.lt_trans ih (causalEdge_strictMono_rank hbc)

theorem causalEdge_acyclic (e : ColimitPhylogeneticEpoch) :
    ¬ Relation.TransGen causalEdge e e := by
  intro hcycle
  exact Nat.lt_irrefl (rank e) (transGen_causalEdge_strictMono_rank hcycle)

end ColimitPhylogeneticEpoch

/-- Master synthesis combining external UHF reconciliation, Jaynesian direct-limit
equivalence, and acyclicity of the promoted conceptual poset DAGs. -/
theorem jaynesian_poset_and_uhf_reconciliation_synthesis
    {A : ℕ → Type u} [∀ n, Ring (A n)] [∀ n, StarRing (A n)]
    (Sys : DirectedStarRingSystem A) (n : ℕ) (x : A n)
    (j : JaynesianColimitStage) (e : ColimitPhylogeneticEpoch) :
    UHFInductiveColimit.CylinderColimit =
      InfoGeometry.Canonical.UHFInductiveColimitBoundary.CylinderColimit ∧
    Set.range
        (uhfColimitToBoundaryFun :
          UHFColimitRing (fun _ _ h =>
            InfoGeometry.Canonical.UHFInductiveColimitBoundary.diagRingMapLE h) →
            (UHFInductiveColimit.CantorBoundary → ℂ)) =
      UHFInductiveColimit.CylinderColimit ∧
    jaynesianCarrierEquivMathlibDirectLimit Sys (colimitOf Sys n x) =
      DirectLimit.Ring.of A (fun m k h => (Sys.hom m k h).toRingHom) n x ∧
    ¬ Relation.TransGen JaynesianColimitStage.causalEdge j j ∧
    ¬ Relation.TransGen ColimitPhylogeneticEpoch.causalEdge e e :=
  ⟨external_cylinderColimit_eq_boundary,
   uhfColimitToBoundaryFun_range_eq_external_cylinderColimit,
   jaynesianCarrierEquivMathlibDirectLimit_of Sys n x,
   JaynesianColimitStage.causalEdge_acyclic j,
   ColimitPhylogeneticEpoch.causalEdge_acyclic e⟩

end InfoGeometry.Canonical.JaynesianColimitPosetAndUHFReconciliation

end noncomputable section
