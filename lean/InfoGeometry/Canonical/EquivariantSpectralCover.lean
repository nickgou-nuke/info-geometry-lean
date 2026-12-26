/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.EquivariantSpectralCover

/-- Distinct, labeled spectral points in a topological carrier. The carrier
may be the doubled real plane, without any complex operator arithmetic. -/
abbrev Ordered (I Z : Type*) := {f : I → Z // Function.Injective f}

def labelSetoid (I Z : Type*) : Setoid (Ordered I Z) where
  r a b := Set.range a.val = Set.range b.val
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev Unordered (I Z : Type*) := Quotient (labelSetoid I Z)

def forget {I Z : Type*} (a : Ordered I Z) : Unordered I Z :=
  Quotient.mk _ a

theorem forget_eq_iff {I Z : Type*} (a b : Ordered I Z) :
    forget a = forget b ↔ Set.range a.val = Set.range b.val :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := labelSetoid I Z) h⟩

/-- The labeling cover is a torsor at the set level: if the underlying
spectrum agrees, precisely one permutation matches the sheets. -/
theorem exists_unique_matching {I Z : Type*} (a b : Ordered I Z)
    (h : forget a = forget b) :
    ∃! p : Equiv.Perm I, ∀ i, a.val i = b.val (p i) := by
  classical
  have hr := (forget_eq_iff a b).mp h
  have he (i : I) : ∃ j, b.val j = a.val i := by
    have hm : a.val i ∈ Set.range b.val := by rw [← hr]; exact ⟨i,rfl⟩
    exact hm
  let f : I → I := fun i => Classical.choose (he i)
  have hf (i : I) : b.val (f i) = a.val i := Classical.choose_spec (he i)
  have hinj : Function.Injective f := by
    intro i j hij
    apply a.property
    rw [← hf i, ← hf j, hij]
  have hsurj : Function.Surjective f := by
    intro j
    have hm : b.val j ∈ Set.range a.val := by rw [hr]; exact ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := hm
    exact ⟨i,b.property ((hf i).trans hi)⟩
  let p := Equiv.ofBijective f ⟨hinj,hsurj⟩
  refine ⟨p,fun i => (hf i).symm,?_⟩
  intro q hq
  ext i
  apply b.property
  exact (hq i).symm.trans (hf i).symm

/-- Reindexing cannot change the underlying spectrum. -/
def relabel {I Z : Type*} (a : Ordered I Z) (p : Equiv.Perm I) : Ordered I Z :=
  ⟨a.val ∘ p,a.property.comp p.injective⟩

theorem relabel_forget {I Z : Type*} (a : Ordered I Z) (p : Equiv.Perm I) :
    forget (relabel a p) = forget a := by
  apply (forget_eq_iff _ _).mpr
  ext z
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨p i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨p.symm i,by simpa [relabel] using hi⟩

section ActualCover
variable {I Z : Type*}

instance : MulAction (Equiv.Perm I) (Ordered I Z) where
  smul p a := relabel a p.symm
  one_smul a := by
    apply Subtype.ext
    funext i
    rfl
  mul_smul p q a := by
    apply Subtype.ext
    funext i
    change a.val ((p*q)⁻¹ i)=a.val (q⁻¹ (p⁻¹ i))
    rw [mul_inv_rev] <;> rfl

theorem action_free (a : Ordered I Z) (p : Equiv.Perm I)
    (h : p • a=a) : p=1 := by
  have he : p⁻¹=1 := by
    ext i
    apply a.property
    exact congrArg (fun x : Ordered I Z => x.val i) h
  simpa using congrArg Inv.inv he

theorem forget_eq_orbit (a b : Ordered I Z) :
    forget a=forget b ↔ a ∈ MulAction.orbit (Equiv.Perm I) b := by
  constructor
  · intro h
    obtain ⟨p,hp,_⟩ := exists_unique_matching a b h
    apply MulAction.mem_orbit_iff.mpr
    refine ⟨p.symm,?_⟩
    apply Subtype.ext
    funext i
    exact (hp i).symm
  · intro h
    obtain ⟨p,hp⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hp]
    exact relabel_forget b p.symm

variable [TopologicalSpace Z]

theorem continuous_relabel (p : Equiv.Perm I) :
    Continuous (fun a : Ordered I Z => relabel a p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  exact (continuous_apply (p i)).comp continuous_subtype_val

theorem forget_quotientMap :
    Topology.IsQuotientMap (forget : Ordered I Z → Unordered I Z) :=
  isQuotientMap_quotient_mk'

/-- Native finite permutation quotient is a covering map. Separate
each nonidentity translate of a point in the Hausdorff space, then take
the finite intersection of the resulting neighborhoods. -/
theorem configuration_cover [Finite I] [T2Space Z] :
    IsQuotientCoveringMap (forget : Ordered I Z → Unordered I Z) (Equiv.Perm I) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  rw [isQuotientCoveringMap_iff]
  refine ⟨forget_quotientMap,⟨fun p => continuous_relabel p.symm⟩,
    fun {a b} => forget_eq_orbit a b,?_⟩
  intro e
  have hs (p : {p : Equiv.Perm I // p≠1}) :
      ∃ U V : Set (Ordered I Z), IsOpen U ∧ IsOpen V ∧
        e ∈ U ∧ p.val • e ∈ V ∧ Disjoint U V := by
    apply t2_separation
    intro he
    exact p.property (action_free e p.val he.symm)
  choose A B hA hB heA heB hdis using hs
  let V : Set (Ordered I Z) := ⋂ p : {p : Equiv.Perm I // p≠1},
    A p ∩ (fun x => p.val • x) ⁻¹' B p
  have hopen : IsOpen V := by
    apply isOpen_iInter_of_finite
    intro p
    exact (hA p).inter ((hB p).preimage (continuous_relabel p.val.symm))
  have he : e ∈ V := by
    apply Set.mem_iInter.mpr
    intro p
    exact ⟨heA p,heB p⟩
  refine ⟨V,hopen.mem_nhds he,?_⟩
  intro p hp
  by_contra hn
  let q : {p : Equiv.Perm I // p≠1} := ⟨p,hn⟩
  obtain ⟨y,⟨hyimg,hyV⟩⟩ := hp
  obtain ⟨x,hxV,hxy⟩ := hyimg
  have hx := (Set.mem_iInter.mp hxV) q
  have hy := (Set.mem_iInter.mp hyV) q
  have hyB : y ∈ B q := by
    rw [← hxy]
    exact hx.2
  exact Set.disjoint_left.mp (hdis q) hy.1 hyB

theorem native_covering_map [Finite I] [T2Space Z] :
    IsCoveringMap (forget : Ordered I Z → Unordered I Z) :=
  IsQuotientCoveringMap.isCoveringMap _ (Equiv.Perm I) configuration_cover

/-- Actual Mathlib lift of a continuous configuration path. -/
def liftConfigurationPath [Finite I] [T2Space Z]
    (gamma : C(unitInterval, Unordered I Z)) (a : Ordered I Z)
    (h : gamma 0=forget a) : C(unitInterval, Ordered I Z) :=
  native_covering_map.liftPath gamma a h

theorem liftConfigurationPath_projects [Finite I] [T2Space Z]
    (gamma : C(unitInterval, Unordered I Z)) (a : Ordered I Z)
    (h : gamma 0=forget a) (t : unitInterval) :
    forget (liftConfigurationPath gamma a h t)=gamma t := by
  exact congrFun (native_covering_map.liftPath_lifts gamma a h) t

theorem liftConfigurationPath_start [Finite I] [T2Space Z]
    (gamma : C(unitInterval, Unordered I Z)) (a : Ordered I Z)
    (h : gamma 0=forget a) : liftConfigurationPath gamma a h 0=a :=
  native_covering_map.liftPath_zero gamma a h

/-- Choosing an ordered basepoint gives the native monodromy homomorphism
into the OPPOSITE deck permutation group. This convention tracks the
right action of loop concatenation on the labeling torsor. -/
def labelMonodromyOpp [Finite I] [T2Space Z] (a : Ordered I Z) :
    FundamentalGroup (Unordered I Z) (forget a) →* (Equiv.Perm I)ᵐᵒᵖ :=
  configuration_cover.fundamentalGroupToMulOpposite ⟨a,rfl⟩

theorem lift_endpoint_homotopy [Finite I] [T2Space Z]
    (g h : C(unitInterval, Unordered I Z)) (a : Ordered I Z)
    (hg : g 0=forget a) (hh : h 0=forget a)
    (he : g.HomotopicRel h {0,1}) :
    liftConfigurationPath g a hg 1=liftConfigurationPath h a hh 1 :=
  native_covering_map.liftPath_apply_one_eq_of_homotopicRel he a hg hh

end ActualCover

section Topology
variable {I Z X : Type*} [Finite I] [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace X] [PreconnectedSpace X]

/-- Uniqueness of continuous sheet lifts over a connected parameter space.
This is the actual topological uniqueness argument: the equal-sheet locus
is closed, and its complement is a finite union of closed loci. -/
theorem lift_eq_of_initial (f g : X → I → Z)
    (hf : ∀ i, Continuous (fun x => f x i))
    (hg : ∀ i, Continuous (fun x => g x i))
    (hinj : ∀ x, Function.Injective (g x))
    (hrange : ∀ x i, ∃ j, f x i = g x j)
    (x₀ : X) (h₀ : f x₀ = g x₀) :
    f=g := by
  classical
  funext x i
  let E : Set X := {x | f x i=g x i}
  have hclosed : IsClosed E := isClosed_eq (hf i) (hg i)
  have hcompl : Eᶜ = ⋃ j : {j : I // j ≠ i}, {x : X | f x i=g x j.val} := by
    ext y
    simp only [Set.mem_compl_iff, E, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · intro hy
      obtain ⟨j,hj⟩ := hrange y i
      have hji : j≠i := by intro h; subst j; exact hy hj
      exact ⟨⟨j,hji⟩,hj⟩
    · rintro ⟨j,hj⟩ h
      exact j.property ((hinj y) (hj.symm.trans h))
  have hopen : IsOpen E := by
    have hc : IsClosed Eᶜ := by
      rw [hcompl]
      exact isClosed_iUnion_of_finite fun j => isClosed_eq (hf i) (hg j.val)
    exact isClosed_compl_iff.mp hc
  have hall : E = Set.univ := (show IsClopen E from ⟨hclosed,hopen⟩).eq_univ
    ⟨x₀,congrFun h₀ i⟩
  have hx : x ∈ E := by rw [hall]; exact Set.mem_univ _
  exact hx

/-- Two continuous labelings matching at one parameter match by the same
permutation everywhere. Neither existence of analytic roots nor a covering
theorem for a polynomial family is assumed here. -/
theorem matching_constant (f g : X → I → Z) (p : Equiv.Perm I)
    (hf : ∀ i, Continuous (fun x => f x i))
    (hg : ∀ i, Continuous (fun x => g x i))
    (hinj : ∀ x, Function.Injective (g x))
    (hrange : ∀ x i, ∃ j, f x i=g x j)
    (x₀ : X) (h₀ : ∀ i, f x₀ i=g x₀ (p i)) :
    ∀ x i, f x i=g x (p i) := by
  have hh : f = (fun x i => g x (p i)) :=
    lift_eq_of_initial f (fun x i => g x (p i)) hf (fun i => hg (p i))
      (fun x => (hinj x).comp p.injective)
      (fun x i => by
        obtain ⟨j, hj⟩ := hrange x i
        exact ⟨p.symm j, by simpa using hj⟩)
      x₀ (funext h₀)
  intro x i
  exact congrFun (congrFun hh x) i

end Topology

section Reflection
variable {I Z X : Type*} [Finite I] [TopologicalSpace Z] [T2Space Z]
    [TopologicalSpace X] [PreconnectedSpace X]

/-- Equivariant lift uniqueness forces the endpoint permutation to
commute with reflection when the path itself is reflection invariant.
For a reflected *different* path the correct relation is conjugacy. -/
theorem reflection_endpoint_commutes (f : X → I → Z) (R : Z → Z)
    (sigma p : Equiv.Perm I) (hR : Continuous R)
    (hf : ∀ i, Continuous (fun x => f x i))
    (hinj : ∀ x, Function.Injective (f x))
    (hclosed : ∀ x i, ∃ j, R (f x i)=f x j)
    (x₀ x₁ : X)
    (h₀ : ∀ i, R (f x₀ i)=f x₀ (sigma i))
    (h₁ : ∀ i, f x₁ i=f x₀ (p i)) :
    ∀ i, sigma (p i)=p (sigma i) := by
  have hall := matching_constant (fun x i => R (f x i)) f sigma
    (fun i => hR.comp (hf i)) hf hinj hclosed x₀ h₀
  intro i
  apply hinj x₀
  calc
    f x₀ (sigma (p i)) = R (f x₀ (p i)) := (h₀ _).symm
    _ = R (f x₁ i) := by rw [h₁]
    _ = f x₁ (sigma i) := hall x₁ i
    _ = _ := h₁ _

end Reflection
end InfoGeometry.Canonical.EquivariantSpectralCover
