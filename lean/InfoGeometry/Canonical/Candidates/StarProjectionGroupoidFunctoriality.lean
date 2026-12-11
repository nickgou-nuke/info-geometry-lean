/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid
import InfoGeometry.Categorical.PartialIsometryGroupoid
import InfoGeometry.Categorical.StarProjectionPartialIsometryBridge
import InfoGeometry.OperatorAlgebra.SymmetryInvariants
import InfoGeometry.Canonical.Cl11TraceGNSHilbertColimitBridge

/-!
# Functoriality and tracial invariants for star-projection groupoids

This module makes both the unitary action groupoid
(`StarProjectionUnitaryActionGroupoid.ActionGroupoid`) and the supported
partial-isometry groupoid (`PartialIsometryGroupoid.Projection`) functorial
under unital star-ring homomorphisms (`→⋆+*`), proves strict naturality of
the bridge functor `unitaryActionToPartialIsometry`, connects unitary
conjugation to `OperatorAlgebra.SymmetryAction` and tracial/state
invariance, and bundles the stage-1 `Cl(1,1)` embedding into `CStarMatrixStage 1`
as a unital star-ring homomorphism (and `ℝ`-star-algebra homomorphism).

The two groupoids remain strictly distinct: explicit non-faithfulness and
proper-isometry non-conjugacy witnesses show that the bridge functor is
neither faithful in general nor an equivalence.
-/

set_option autoImplicit false

noncomputable section

open scoped ComplexOrder

namespace InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality

open CategoryTheory
open InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.Cl11CuntzCoherentIndexTopologicalBridge
open InfoGeometry.Canonical.Cl11TraceGNSColimitBridge
open InfoGeometry.Canonical.Cl11TraceGNSHilbertColimitBridge

/-! ## 1. Unital star-ring homomorphisms (`→⋆+*`) -/

/-- A unital ⋆-ring homomorphism preserves `0`, `1`, `+`, `*`, and `star`. -/
def StarRingHom (A B : Type*) [NonAssocSemiring A] [Star A]
    [NonAssocSemiring B] [Star B] : Type _ :=
  {f : A →+* B // ∀ a : A, f (star a) = star (f a)}

/-- `A →⋆+* B` denotes the type of unital star-ring homomorphisms from `A` to `B`. -/
scoped infixr:25 " →⋆+* " => StarRingHom

namespace StarRingHom

section Basic

variable {A B C : Type*}
variable [NonAssocSemiring A] [Star A]
variable [NonAssocSemiring B] [Star B]
variable [NonAssocSemiring C] [Star C]

instance : FunLike (A →⋆+* B) A B where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (RingHom.coe_inj h)

instance : RingHomClass (A →⋆+* B) A B where
  map_mul f := f.1.map_mul
  map_one f := f.1.map_one
  map_add f := f.1.map_add
  map_zero f := f.1.map_zero

instance : StarHomClass (A →⋆+* B) A B where
  map_star f := f.2

def toRingHom (f : A →⋆+* B) : A →+* B := f.1

theorem map_star' (f : A →⋆+* B) (a : A) :
    f.toRingHom (star a) = star (f.toRingHom a) := f.2 a

@[simp] theorem coe_toRingHom (f : A →⋆+* B) : ⇑f.toRingHom = f := rfl

@[ext] theorem ext {f g : A →⋆+* B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- Construct a `StarRingHom` from any bundled unital star-ring homomorphism class. -/
def ofClass {F : Type*} [FunLike F A B] [RingHomClass F A B] [StarHomClass F A B]
    (f : F) : A →⋆+* B :=
  ⟨(f : A →+* B), map_star f⟩

@[simp] theorem coe_ofClass {F : Type*} [FunLike F A B] [RingHomClass F A B]
    [StarHomClass F A B] (f : F) : ⇑(ofClass f) = f := rfl

@[simp] theorem ofClass_apply {F : Type*} [FunLike F A B] [RingHomClass F A B]
    [StarHomClass F A B] (f : F) (a : A) : ofClass f a = f a := rfl

/-- The identity unital star-ring homomorphism. -/
def id (A : Type*) [NonAssocSemiring A] [Star A] : A →⋆+* A :=
  ⟨RingHom.id A, fun _ => rfl⟩

instance (A : Type*) [NonAssocSemiring A] [Star A] : Inhabited (A →⋆+* A) :=
  ⟨StarRingHom.id A⟩

@[simp] theorem id_apply (a : A) : StarRingHom.id A a = a := rfl

/-- Composition of unital star-ring homomorphisms. -/
def comp (g : B →⋆+* C) (f : A →⋆+* B) : A →⋆+* C :=
  ⟨g.1.comp f.1, fun a => by
    change g (f (star a)) = star (g (f a))
    rw [map_star f, map_star g]⟩

@[simp] theorem comp_apply (g : B →⋆+* C) (f : A →⋆+* B) (a : A) :
    g.comp f a = g (f a) := rfl

end Basic

end StarRingHom

/-! ## 2. Functoriality on star projections, unitary action, and partial isometries -/

section Functoriality

/-- Push a star projection forward along a unital star-ring homomorphism. -/
def mapStarProjection {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) (p : StarProjectionUnitaryActionGroupoid.Point A) :
    StarProjectionUnitaryActionGroupoid.Point B :=
  ⟨φ p.1, p.2.map φ⟩

@[simp] theorem mapStarProjection_val {A B : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] (φ : A →⋆+* B)
    (p : StarProjectionUnitaryActionGroupoid.Point A) :
    (mapStarProjection φ p : B) = φ p.1 := rfl

@[simp] theorem mapStarProjection_id {A : Type*} [Ring A] [StarRing A]
    (p : StarProjectionUnitaryActionGroupoid.Point A) :
    mapStarProjection (StarRingHom.id A) p = p :=
  Subtype.ext rfl

@[simp] theorem mapStarProjection_comp {A B C : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] [Ring C] [StarRing C]
    (ψ : B →⋆+* C) (φ : A →⋆+* B)
    (p : StarProjectionUnitaryActionGroupoid.Point A) :
    mapStarProjection (ψ.comp φ) p = mapStarProjection ψ (mapStarProjection φ p) :=
  Subtype.ext rfl

/-- Pushforward functor on the unitary conjugation action groupoid of star projections. -/
def unitaryActionGroupoidMap {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid A ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid B where
  obj x := StarProjectionUnitaryActionGroupoid.object B (mapStarProjection φ x.back)
  map {x y} f := by
    let u : unitary A := f.hom
    refine Functor.Elements.homMk (Unitary.map (StarMonoidHom.ofClass φ) u) ?_
    apply Subtype.ext
    have hval : (u : A) * (x.back : A) * star (u : A) = (y.back : A) :=
      congrArg Subtype.val f.map_val
    change φ (u : A) * φ (x.back : A) * star (φ (u : A)) = φ (y.back : A)
    rw [← map_star φ, ← map_mul φ, ← map_mul φ, hval]
  map_id _ := by
    apply Functor.Elements.hom_ext
    exact Subtype.ext (map_one φ)
  map_comp {x y z} f g := by
    apply Functor.Elements.hom_ext
    let u : unitary A := f.hom
    let v : unitary A := g.hom
    exact Subtype.ext (map_mul φ (v : A) (u : A))

@[simp] theorem unitaryActionGroupoidMap_obj_back {A B : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] (φ : A →⋆+* B)
    (x : StarProjectionUnitaryActionGroupoid.ActionGroupoid A) :
    ((unitaryActionGroupoidMap φ).obj x).back = mapStarProjection φ x.back := rfl

@[simp] theorem unitaryActionGroupoidMap_map_hom {A B : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] (φ : A →⋆+* B)
    {x y : StarProjectionUnitaryActionGroupoid.ActionGroupoid A} (f : x ⟶ y) :
    ((unitaryActionGroupoidMap φ).map f).hom =
      Unitary.map (StarMonoidHom.ofClass φ) f.hom := rfl

theorem unitaryActionGroupoidMap_id {A : Type*} [Ring A] [StarRing A] :
    unitaryActionGroupoidMap (StarRingHom.id A) =
      𝟭 (StarProjectionUnitaryActionGroupoid.ActionGroupoid A) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq ?_)
  apply Functor.Elements.hom_ext
  rfl

theorem unitaryActionGroupoidMap_comp {A B C : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] [Ring C] [StarRing C]
    (φ : A →⋆+* B) (ψ : B →⋆+* C) :
    unitaryActionGroupoidMap (ψ.comp φ) =
      unitaryActionGroupoidMap φ ⋙ unitaryActionGroupoidMap ψ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq ?_)
  apply Functor.Elements.hom_ext
  rfl

/-- Pushforward functor on the supported partial-isometry groupoid of star projections. -/
def partialIsometryGroupoidMap {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) :
    PartialIsometryGroupoid.Projection A ⥤ PartialIsometryGroupoid.Projection B where
  obj p := mapStarProjection φ p
  map {p q} v :=
    { val := φ v.val
      partial_isometry := by
        simpa [map_mul, map_star] using congrArg φ v.partial_isometry
      source_eq := by
        change star (φ v.val) * φ v.val = φ (p : A)
        rw [← map_star, ← map_mul, ← v.source_eq]
        rfl
      range_eq := by
        change φ v.val * star (φ v.val) = φ (q : A)
        rw [← map_star, ← map_mul, ← v.range_eq]
        rfl }
  map_id _ := by
    apply PartialIsometryGroupoid.Arrow.ext
    rfl
  map_comp {p q r} v w := by
    apply PartialIsometryGroupoid.Arrow.ext
    exact map_mul φ w.val v.val

@[simp] theorem partialIsometryGroupoidMap_obj_coe {A B : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] (φ : A →⋆+* B) (p : PartialIsometryGroupoid.Projection A) :
    (((partialIsometryGroupoidMap φ).obj p : PartialIsometryGroupoid.Projection B) : B) =
      φ (p : A) := rfl

@[simp] theorem partialIsometryGroupoidMap_map_val {A B : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] (φ : A →⋆+* B)
    {p q : PartialIsometryGroupoid.Projection A} (v : p ⟶ q) :
    ((partialIsometryGroupoidMap φ).map v).val = φ v.val := rfl

theorem partialIsometryGroupoidMap_id {A : Type*} [Ring A] [StarRing A] :
    partialIsometryGroupoidMap (StarRingHom.id A) =
      𝟭 (PartialIsometryGroupoid.Projection A) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq ?_)
  apply PartialIsometryGroupoid.Arrow.ext
  rfl

theorem partialIsometryGroupoidMap_comp {A B C : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] [Ring C] [StarRing C]
    (φ : A →⋆+* B) (ψ : B →⋆+* C) :
    partialIsometryGroupoidMap (ψ.comp φ) =
      partialIsometryGroupoidMap φ ⋙ partialIsometryGroupoidMap ψ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq ?_)
  apply PartialIsometryGroupoid.Arrow.ext
  rfl

/-- Class-polymorphic wrapper for `unitaryActionGroupoidMap`. -/
def unitaryActionGroupoidMapOfHom {A B F : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] [FunLike F A B] [RingHomClass F A B] [StarHomClass F A B]
    (φ : F) :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid A ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid B :=
  unitaryActionGroupoidMap (StarRingHom.ofClass φ)

/-- Class-polymorphic wrapper for `partialIsometryGroupoidMap`. -/
def partialIsometryGroupoidMapOfHom {A B F : Type*} [Ring A] [StarRing A]
    [Ring B] [StarRing B] [FunLike F A B] [RingHomClass F A B] [StarHomClass F A B]
    (φ : F) :
    PartialIsometryGroupoid.Projection A ⥤ PartialIsometryGroupoid.Projection B :=
  partialIsometryGroupoidMap (StarRingHom.ofClass φ)

/-! ## 3. Strict naturality square for `unitaryActionToPartialIsometry` -/

theorem unitaryActionToPartialIsometry_naturality_obj
    {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) (x : StarProjectionUnitaryActionGroupoid.ActionGroupoid A) :
    (unitaryActionGroupoidMap φ ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry).obj x =
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        partialIsometryGroupoidMap φ).obj x :=
  rfl

theorem unitaryActionToPartialIsometry_naturality_map_val
    {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) {x y : StarProjectionUnitaryActionGroupoid.ActionGroupoid A}
    (f : x ⟶ y) :
    ((unitaryActionGroupoidMap φ ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry).map f).val =
      ((StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        partialIsometryGroupoidMap φ).map f).val := by
  let u : unitary A := f.hom
  change φ (u : A) * φ (x.back : A) = φ ((u : A) * (x.back : A))
  exact (map_mul φ (u : A) (x.back : A)).symm

theorem unitaryActionToPartialIsometry_naturality
    {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) {x y : StarProjectionUnitaryActionGroupoid.ActionGroupoid A}
    (f : x ⟶ y) :
    (unitaryActionGroupoidMap φ ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry).map f =
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        partialIsometryGroupoidMap φ).map f := by
  apply PartialIsometryGroupoid.Arrow.ext
  exact unitaryActionToPartialIsometry_naturality_map_val φ f

theorem unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry
    {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]
    (φ : A →⋆+* B) :
    unitaryActionGroupoidMap φ ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        partialIsometryGroupoidMap φ := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq ?_)
  exact unitaryActionToPartialIsometry_naturality φ f

end Functoriality

/-! ## 4. `SymmetryAction`, tracial invariance, and partial-isometry sandwiches -/

section SymmetryAndTraces

/-- Unitary conjugation on an ambient star ring as an `OperatorAlgebra.SymmetryAction`. -/
def unitaryConjugationSymmetryAction (B : Type*) [Ring B] [StarRing B] :
    SymmetryAction (unitary B) B where
  act u :=
    { toFun := fun x => (u : B) * x * star (u : B)
      invFun := fun y => star (u : B) * y * (u : B)
      left_inv := fun x => by
        calc
          star (u : B) * ((u : B) * x * star (u : B)) * (u : B) =
              (star (u : B) * (u : B)) * x * (star (u : B) * (u : B)) := by noncomm_ring
          _ = x := by rw [Unitary.star_mul_self_of_mem u.prop, one_mul, mul_one]
      right_inv := fun y => by
        calc
          (u : B) * (star (u : B) * y * (u : B)) * star (u : B) =
              ((u : B) * star (u : B)) * y * ((u : B) * star (u : B)) := by noncomm_ring
          _ = y := by rw [Unitary.mul_star_self_of_mem u.prop, one_mul, mul_one]
      map_mul' := fun x y => by
        calc
          (u : B) * (x * y) * star (u : B) =
              (u : B) * x * (1 : B) * y * star (u : B) := by noncomm_ring
          _ = (u : B) * x * (star (u : B) * (u : B)) * y * star (u : B) := by
            rw [Unitary.star_mul_self_of_mem u.prop]
          _ = ((u : B) * x * star (u : B)) * ((u : B) * y * star (u : B)) := by noncomm_ring
      map_add' := fun x y => by noncomm_ring }
  act_one x := by
    change (1 : B) * x * star (1 : B) = x
    simp
  act_mul u v x := by
    change ((u * v : unitary B) : B) * x * star ((u * v : unitary B) : B) =
      (u : B) * ((v : B) * x * star (v : B)) * star (u : B)
    simp only [Submonoid.coe_mul, star_mul]
    noncomm_ring

theorem unitaryConjugationSymmetryAction_act_apply {B : Type*} [Ring B] [StarRing B]
    (u : unitary B) (x : B) :
    (unitaryConjugationSymmetryAction B).act u x = (u : B) * x * star (u : B) :=
  rfl

theorem unitaryConjugationSymmetryAction_conjugate {B : Type*} [Ring B] [StarRing B]
    (u : unitary B) (p : StarProjectionUnitaryActionGroupoid.Point B) :
    ((StarProjectionUnitaryActionGroupoid.conjugate B u p : _) : B) =
      (unitaryConjugationSymmetryAction B).act u (p : B) :=
  rfl

theorem unitaryConjugationSymmetryAction_hom_map {B : Type*} [Ring B] [StarRing B]
    {x y : StarProjectionUnitaryActionGroupoid.ActionGroupoid B} (f : x ⟶ y) :
    (unitaryConjugationSymmetryAction B).act f.hom (x.back : B) = (y.back : B) :=
  congrArg Subtype.val f.map_val

/-- Any cyclic functional defines an invariant readout for unitary conjugation. -/
def tracialInvariantReadout {B F : Type*} [Ring B] [StarRing B]
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a)) :
    InvariantReadout (unitaryConjugationSymmetryAction B) F :=
  InvariantReadout.mk τ (fun u x => by
    change τ ((u : B) * x * star (u : B)) = τ x
    rw [mul_assoc, hτ (u : B) (x * star (u : B)), mul_assoc,
      Unitary.coe_star_mul_self, mul_one])

@[simp] theorem tracialInvariantReadout_read {B F : Type*} [Ring B] [StarRing B]
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a)) :
    (tracialInvariantReadout τ hτ).read = τ :=
  rfl

/-- Murray–von Neumann equal trace: partial-isometry equivalent star projections
have equal cyclic trace. -/
theorem partialIsometry_trace_eq {B F : Type*} [Ring B] [StarRing B]
    (τ : B → F) (hτ : ∀ a b : B, τ (a * b) = τ (b * a))
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) :
    τ (q : B) = τ (p : B) := by
  rw [← v.range_eq, ← v.source_eq]
  exact hτ v.val (star v.val)

/-- Tracial sandwich invariance for a partial isometry `v : p ⟶ q`. -/
theorem partialIsometry_state_sandwich {B F : Type*} [Ring B] [StarRing B]
    (ω : B → F) (hω : ∀ a b : B, ω (a * b) = ω (b * a))
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) (x : B) :
    ω (v.val * x * star v.val) = ω ((p : B) * x * (p : B)) := by
  have h1 : ω (v.val * x * star v.val) = ω ((p : B) * x) := by
    calc
      ω (v.val * x * star v.val) = ω (v.val * (x * star v.val)) := by rw [mul_assoc]
      _ = ω ((x * star v.val) * v.val) := hω v.val (x * star v.val)
      _ = ω (x * (star v.val * v.val)) := by rw [mul_assoc]
      _ = ω (x * (p : B)) := by rw [← v.source_eq]; rfl
      _ = ω ((p : B) * x) := hω x (p : B)
  have h2 : ω ((p : B) * x * (p : B)) = ω ((p : B) * x) := by
    calc
      ω ((p : B) * x * (p : B)) = ω ((p : B) * ((p : B) * x)) := hω ((p : B) * x) (p : B)
      _ = ω (((p : B) * (p : B)) * x) := by rw [mul_assoc]
      _ = ω ((p : B) * x) := by rw [p.2.isIdempotentElem.eq]
  exact h1.trans h2.symm

/-- Specialization of `partialIsometry_state_sandwich` to elements supported on `p`. -/
theorem partialIsometry_state_sandwich_of_supported {B F : Type*} [Ring B] [StarRing B]
    (ω : B → F) (hω : ∀ a b : B, ω (a * b) = ω (b * a))
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) {x : B}
    (hx_left : (p : B) * x = x) (hx_right : x * (p : B) = x) :
    ω (v.val * x * star v.val) = ω x := by
  rw [partialIsometry_state_sandwich ω hω v x, hx_left, hx_right]

/-- General (non-tracial) projection sandwich identity for a partial isometry `v : p ⟶ q`. -/
theorem partialIsometry_projection_sandwich {B : Type*} [Ring B] [StarRing B]
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) :
    v.val * (p : B) * star v.val = (q : B) := by
  rw [v.source_support]
  exact v.range_eq

/-- General (non-tracial) corner sandwich identities for a partial isometry `v : p ⟶ q`. -/
theorem partialIsometry_corner_sandwich {B : Type*} [Ring B] [StarRing B]
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) (y : B) :
    v.val * (star v.val * y * v.val) * star v.val = (q : B) * y * (q : B) := by
  have hrange : v.val * star v.val = (q : B) := v.range_eq
  calc
    v.val * (star v.val * y * v.val) * star v.val =
        (v.val * star v.val) * y * (v.val * star v.val) := by noncomm_ring
    _ = (q : B) * y * (q : B) := by rw [hrange]

/-- Any `InvariantReadout` for unitary conjugation satisfies sandwich invariance along
`arrowOfUnitary`. -/
theorem unitaryArrow_invariantReadout_sandwich {B F : Type*} [Ring B] [StarRing B]
    (R : InvariantReadout (unitaryConjugationSymmetryAction B) F)
    {x y : StarProjectionUnitaryActionGroupoid.ActionGroupoid B} (f : x ⟶ y) (a : B) :
    R.read ((StarProjectionPartialIsometryBridge.arrowOfUnitary f).val * a *
        star (StarProjectionPartialIsometryBridge.arrowOfUnitary f).val) =
      R.read ((x.back : B) * a * (x.back : B)) := by
  let u : unitary B := f.hom
  have hval : (StarProjectionPartialIsometryBridge.arrowOfUnitary f).val * a *
        star (StarProjectionPartialIsometryBridge.arrowOfUnitary f).val =
      (unitaryConjugationSymmetryAction B).act u ((x.back : B) * a * (x.back : B)) := by
    change ((u : B) * (x.back : B)) * a * star ((u : B) * (x.back : B)) =
      (u : B) * ((x.back : B) * a * (x.back : B)) * star (u : B)
    rw [star_mul, x.back.property.isSelfAdjoint.star_eq]
    noncomm_ring
  rw [hval]
  exact R.invariant u ((x.back : B) * a * (x.back : B))

/-- Non-tracial positivity of partial-isometry conjugation under any positive linear map. -/
theorem partialIsometry_positiveFunctional_nonneg {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (ω : B →ₚ[ℂ] ℂ)
    {p q : PartialIsometryGroupoid.Projection B}
    (v : PartialIsometryGroupoid.Arrow p q) (x : B) :
    0 ≤ ω (v.val * (star x * x) * star v.val) := by
  have hsq : v.val * (star x * x) * star v.val =
      star (x * star v.val) * (x * star v.val) := by
    rw [star_mul, star_star]
    noncomm_ring
  rw [hsq]
  exact map_nonneg ω (star_mul_self_nonneg (x * star v.val))

end SymmetryAndTraces

/-! ## 5. `Cl(1,1)` Stage-1 unital star-ring and `ℝ`-star-algebra embeddings -/

section Cl11StageOne

/-- The stage-1 `Cl(1,1)`-to-`CStarMatrixStage 1` embedding as a unital `StarRingHom`. -/
def cl11StageOneToCStarMatrixStarRingHom : MatStage 1 →⋆+* CStarMatrixStage 1 :=
  ⟨cl11StageOneToCStarMatrixRingHom, fun X => by
    change CStarMatrix.ofMatrixStarAlgEquiv (coherentComplexifyClStage 1 (star X)) =
      star (CStarMatrix.ofMatrixStarAlgEquiv (coherentComplexifyClStage 1 X))
    rw [coherentComplexifyClStage_star 1 X, map_star]⟩

@[simp] theorem cl11StageOneToCStarMatrixStarRingHom_apply (X : MatStage 1) :
    cl11StageOneToCStarMatrixStarRingHom X = cl11StageOneToCStarMatrix X :=
  rfl

/-- The stage-1 `Cl(1,1)`-to-`CStarMatrixStage 1` unital star-ring embedding is injective. -/
theorem cl11StageOneToCStarMatrixStarRingHom_injective :
    Function.Injective cl11StageOneToCStarMatrixStarRingHom := by
  intro X Y hXY
  apply coherentComplexifyClStage_injective 1
  exact CStarMatrix.ofMatrixStarAlgEquiv.injective hXY

/-- The stage-1 `Cl(1,1)`-to-`CStarMatrixStage 1` embedding as an `ℝ`-star-algebra
homomorphism. -/
def cl11StageOneToCStarMatrixStarAlgHom : MatStage 1 →⋆ₐ[ℝ] CStarMatrixStage 1 where
  toRingHom := cl11StageOneToCStarMatrixRingHom
  commutes' r := by
    change CStarMatrix.ofMatrixStarAlgEquiv
        (coherentComplexifyClStage 1 (algebraMap ℝ (MatStage 1) r)) =
      algebraMap ℝ (CStarMatrixStage 1) r
    rw [(coherentComplexifyClStage 1).commutes r]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change CStarMatrix.ofMatrixStarAlgEquiv ((r : ℂ) • (1 : CoherentComplexStage 1)) =
      (r : ℂ) • (1 : CStarMatrixStage 1)
    rw [map_smul, map_one]
  map_star' := cl11StageOneToCStarMatrixStarRingHom.map_star'

@[simp] theorem cl11StageOneToCStarMatrixStarAlgHom_apply (X : MatStage 1) :
    cl11StageOneToCStarMatrixStarAlgHom X = cl11StageOneToCStarMatrixStarRingHom X :=
  rfl

/-- Pushforward of unitary conjugation along the stage-1 Clifford embedding. -/
def cl11StageOneUnitaryActionGroupoidMap :
    StarProjectionUnitaryActionGroupoid.ActionGroupoid (MatStage 1) ⥤
      StarProjectionUnitaryActionGroupoid.ActionGroupoid (CStarMatrixStage 1) :=
  unitaryActionGroupoidMap cl11StageOneToCStarMatrixStarRingHom

/-- Pushforward of supported partial isometries along the stage-1 Clifford embedding. -/
def cl11StageOnePartialIsometryGroupoidMap :
    PartialIsometryGroupoid.Projection (MatStage 1) ⥤
      PartialIsometryGroupoid.Projection (CStarMatrixStage 1) :=
  partialIsometryGroupoidMap cl11StageOneToCStarMatrixStarRingHom

theorem cl11StageOne_unitaryActionToPartialIsometry_naturality :
    cl11StageOneUnitaryActionGroupoidMap ⋙
        StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry =
      StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry ⋙
        cl11StageOnePartialIsometryGroupoidMap :=
  unitaryActionGroupoidMap_comp_unitaryActionToPartialIsometry
    cl11StageOneToCStarMatrixStarRingHom

end Cl11StageOne

/-! ## 6. Strict distinction between `ActionGroupoid` and `PartialIsometryGroupoid` -/

section StrictDistinction

/-- Whenever `(-1 : B) ≠ 1`, the functor `unitaryActionToPartialIsometry` is not
faithful: at the zero projection, both `1` and `-1` act trivially yet map to the
same zero partial-isometry arrow. -/
theorem unitaryActionToPartialIsometry_not_faithful_of_two_ne_zero
    {B : Type*} [Ring B] [StarRing B] (hne : (-1 : B) ≠ 1) :
    ¬ Functor.Faithful (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry
      (B := B)) := by
  intro hfaith
  let p0 : StarProjectionUnitaryActionGroupoid.Point B := ⟨0, IsStarProjection.zero B⟩
  let x0 : StarProjectionUnitaryActionGroupoid.ActionGroupoid B :=
    StarProjectionUnitaryActionGroupoid.object B p0
  let uNeg : unitary B := ⟨-1, by simp [Unitary.mem_iff]⟩
  have hfix : uNeg • p0 = p0 := by
    apply Subtype.ext
    change ((-1 : B) * (0 : B) * star (-1 : B)) = 0
    simp
  let fNeg : x0 ⟶ x0 := Functor.Elements.homMk uNeg hfix
  let fOne : x0 ⟶ x0 := 𝟙 x0
  have himg :
      (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := B)).map fNeg =
        (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry (B := B)).map fOne := by
    apply PartialIsometryGroupoid.Arrow.ext
    change (-1 : B) * (0 : B) = (1 : B) * (0 : B)
    simp
  have heq : fNeg = fOne := hfaith.map_injective himg
  have hhom : fNeg.hom = fOne.hom :=
    congrArg (fun (f : x0 ⟶ x0) => f.hom) heq
  have hval := congrArg (fun (u : unitary B) => (u : B)) hhom
  exact hne hval

/-- Concrete non-faithfulness of `unitaryActionToPartialIsometry` on `MatStage 1`. -/
theorem unitaryActionToPartialIsometry_not_faithful_matStageOne :
    ¬ Functor.Faithful (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry
      (B := MatStage 1)) := by
  apply unitaryActionToPartialIsometry_not_faithful_of_two_ne_zero
  intro h
  have h00 := congrArg (fun M : MatStage 1 => M default default) h
  norm_num at h00

/-- Concrete non-faithfulness of `unitaryActionToPartialIsometry` on `CStarMatrixStage 1`. -/
theorem unitaryActionToPartialIsometry_not_faithful_cstarMatrixStageOne :
    ¬ Functor.Faithful (StarProjectionPartialIsometryBridge.unitaryActionToPartialIsometry
      (B := CStarMatrixStage 1)) := by
  apply unitaryActionToPartialIsometry_not_faithful_of_two_ne_zero
  intro h
  have h00 := congrArg
    (fun M : CStarMatrixStage 1 => (CStarMatrix.ofMatrixStarAlgEquiv.symm M) 0 0) h
  have h1 : ((-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    simpa [map_neg, map_one] using h00
  norm_num at h1

/-- A proper isometry (`star S * S = 1` with `S * star S ≠ 1`) witnesses a
partial-isometry arrow from `1` to `S * star S` while no unitary-conjugation
arrow can exist between those two projections. -/
theorem partialIsometry_not_unitary_conjugate_of_proper_isometry
    {B : Type*} [Ring B] [StarRing B] (S : B)
    (hiso : star S * S = 1) (hproper : S * star S ≠ 1) :
    ∃ q : PartialIsometryGroupoid.Projection B,
      (q : B) = S * star S ∧
      Nonempty (PartialIsometryGroupoid.Arrow (PartialIsometryGroupoid.unitProjection (A := B)) q) ∧
      ¬ Nonempty (StarProjectionUnitaryActionGroupoid.object B
          ⟨1, IsStarProjection.one B⟩ ⟶
        StarProjectionUnitaryActionGroupoid.object B q) := by
  have hq : IsStarProjection (S * star S) := by
    constructor
    · change (S * star S) * (S * star S) = S * star S
      calc
        (S * star S) * (S * star S) = S * (star S * S) * star S := by noncomm_ring
        _ = S * 1 * star S := by rw [hiso]
        _ = S * star S := by simp
    · change star (S * star S) = S * star S
      rw [star_mul, star_star]
  let q : PartialIsometryGroupoid.Projection B := ⟨S * star S, hq⟩
  refine ⟨q, rfl, ?_, ?_⟩
  · refine ⟨{
      val := S
      partial_isometry := by
        calc
          S * star S * S = S * (star S * S) := by rw [mul_assoc]
          _ = S * 1 := by rw [hiso]
          _ = S := by simp
      source_eq := by
        change star S * S = (1 : B)
        exact hiso
      range_eq := rfl }⟩
  · intro ⟨f⟩
    let u : unitary B := f.hom
    have hconj : (u : B) * (1 : B) * star (u : B) = (q : B) :=
      congrArg Subtype.val f.map_val
    have hunit : (u : B) * (1 : B) * star (u : B) = 1 := by
      rw [mul_one, Unitary.mul_star_self_of_mem u.prop]
    exact hproper (hunit.symm.trans hconj).symm

end StrictDistinction

/-- Constructive witness inhabiting `StarRingHom` outside `section Basic` without infix notation. -/
def starRingHomRealId : StarRingHom ℝ ℝ :=
  ⟨RingHom.id ℝ, fun _ => rfl⟩

end InfoGeometry.Canonical.Candidates.StarProjectionGroupoidFunctoriality
