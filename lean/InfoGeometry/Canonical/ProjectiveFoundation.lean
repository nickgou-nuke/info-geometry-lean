/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
InfoGeometry/Canonical/ProjectiveFoundation.lean

Projective foundation for the modular bridge.

This file keeps the base symmetry / carrier / cocycle split explicit:
- symmetry acts on a base space;
- the quantum/Berry phase is a projective cocycle;
- stabilizers extract honest homomorphisms;
- cusp behavior is delegated to filter limits in a separate file.
-/

import Mathlib.Algebra.Group.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace InfoGeometry.Canonical.ProjectiveFoundation

open scoped LinearAlgebra.Projectivization

universe u v w

/--
A minimal Krein-style carrier.

The file keeps the carrier abstract. The projective modular bridge only needs
the existence of an indefinite quadratic form, not a concrete signature.
-/
class KreinSpace (V : Type u) [AddCommGroup V] [Module ℝ V] where
  form : QuadraticForm ℝ V

/-- Concrete non-parametric witness for `KreinSpace`. -/
@[instance_reducible]
def trivialKreinSpace : KreinSpace ℝ where
  form := 0

instance : Inhabited (KreinSpace ℝ) := ⟨trivialKreinSpace⟩

/--
A rotor-valued cocycle over a group action.

This is the projective/multiplier object, not a global homomorphism
`SL(2, ℝ) → R`.
-/
structure ProjectiveRotorCocycle
    (Γ X R : Type*)
    [Group Γ] [MulAction Γ X] [Group R] where
  toFun : Γ → X → R
  map_one : ∀ x, toFun 1 x = 1
  map_mul : ∀ γ δ x, toFun (γ * δ) x = toFun γ (δ • x) * toFun δ x

/-- Concrete non-parametric witness for `ProjectiveRotorCocycle`. -/
def trivialProjectiveRotorCocycle : ProjectiveRotorCocycle Unit Unit Unit where
  toFun _ _ := ()
  map_one _ := rfl
  map_mul _ _ _ := rfl

instance {Γ X R : Type*} [Group Γ] [MulAction Γ X] [Group R] :
    CoeFun (ProjectiveRotorCocycle Γ X R) (fun _ ↦ Γ → X → R) where
  coe := ProjectiveRotorCocycle.toFun

/--
A Lean-native projective linear representation.

The representation itself is linear, but composition is only defined up to a
scalar cocycle. This is the direct algebraic analogue of the usual projective
representation package on Wikipedia.
-/
structure ProjectiveRepresentation
    (k G V : Type*)
    [Group G] [Semiring k] [AddCommMonoid V] [Module k V] where
  /-- The underlying projective linear action. -/
  toLinearEquiv : G → V ≃ₗ[k] V
  /-- The scalar multiplier recording the projective defect. -/
  multiplier : G → G → kˣ
  /-- The identity acts strictly. -/
  map_one : toLinearEquiv 1 = LinearEquiv.refl k V
  /-- Composition is multiplicative up to the scalar multiplier. -/
  map_mul :
    ∀ g h : G,
      ∀ x : V,
        toLinearEquiv (g * h) x =
          (multiplier g h : k) • toLinearEquiv g (toLinearEquiv h x)
  /--
  The multiplier is a normalized 2-cocycle.

  This is the coherence condition that makes the projective defect associative.
  -/
  cocycle : ∀ g h l : G, multiplier g h * multiplier (g * h) l =
    multiplier h l * multiplier g (h * l)
  /-- Normalization on the left identity. -/
  one_left : ∀ g : G, multiplier 1 g = 1
  /-- Normalization on the right identity. -/
  one_right : ∀ g : G, multiplier g 1 = 1

/-- Concrete non-parametric witness for `ProjectiveRepresentation`. -/
def trivialProjectiveRepresentation : ProjectiveRepresentation ℝ Unit ℝ where
  toLinearEquiv _ := LinearEquiv.refl ℝ ℝ
  multiplier _ _ := 1
  map_one := rfl
  map_mul _ _ _ := (one_smul ℝ _).symm
  cocycle _ _ _ := rfl
  one_left _ := rfl
  one_right _ := rfl

namespace ProjectiveRepresentation

variable {k G V : Type*}
  [Group G] [Semiring k] [AddCommMonoid V] [Module k V]

@[simp] theorem multiplier_one_left (P : ProjectiveRepresentation k G V)
    (g : G) :
    P.multiplier 1 g = 1 :=
  P.one_left g

@[simp] theorem multiplier_one_right (P : ProjectiveRepresentation k G V)
    (g : G) :
    P.multiplier g 1 = 1 :=
  P.one_right g

instance : CoeFun (ProjectiveRepresentation k G V) (fun _ ↦ G → V → V) where
  coe P := fun g ↦ P.toLinearEquiv g

@[simp] theorem map_one_apply (P : ProjectiveRepresentation k G V) (x : V) :
    P 1 x = x := by
  simpa using congrArg (fun e : V ≃ₗ[k] V => e x) P.map_one

@[simp] theorem map_mul_apply (P : ProjectiveRepresentation k G V)
    (g h : G) (x : V) :
    P (g * h) x =
      (P.multiplier g h : k) • P g (P h x) :=
  P.map_mul g h x

theorem map_one_eq_id (P : ProjectiveRepresentation k G V) :
    P 1 = id := by
  ext x
  exact P.map_one_apply x

section CocycleBridge

local instance trivialUnitsMulDistribMulAction
    (G : Type*) [Group G] (K : Type*) [Field K] : MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul := by
    intro g h x
    rfl
  one_smul := by
    intro x
    rfl
  smul_mul := by
    intro g x y
    rfl
  smul_one := by
    intro g
    rfl

@[simp] theorem multiplierTrivialAction_smul
    {G : Type*} [Group G] {K : Type*} [Field K] (g : G) (x : Kˣ) :
    g • x = x :=
  rfl

/-- The projective multiplier is a normalized multiplicative 2-cocycle. -/
theorem multiplier_isMulCocycle₂
    {G : Type*} [Group G] {K : Type*} [Field K]
    {V : Type*} [AddCommMonoid V] [Module K V]
    (P : ProjectiveRepresentation K G V) :
    groupCohomology.IsMulCocycle₂ (fun p : G × G => (P.multiplier p.1 p.2 : Kˣ)) := by
  intro g h l
  rw [multiplierTrivialAction_smul]
  rw [mul_comm ((fun p : G × G => (P.multiplier p.1 p.2 : Kˣ)) (g * h, l))
    ((fun p : G × G => (P.multiplier p.1 p.2 : Kˣ)) (g, h))]
  exact P.cocycle g h l

end CocycleBridge

section CocycleBridgeLowDegree

variable (G : Type) [Group G]
variable (K : Type) [Field K]
variable (V : Type) [AddCommMonoid V] [Module K V]

local instance : MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul := by
    intro x y b
    rfl
  one_smul := by
    intro b
    rfl
  smul_mul := by
    intro r x y
    rfl
  smul_one := by
    intro r
    rfl

/-- The projective multiplier canonically defines a Mathlib 2-cocycle. -/
noncomputable def multiplierToCocycles₂ (P : ProjectiveRepresentation K G V) :
    groupCohomology.cocycles₂ (Rep.ofMulDistribMulAction G Kˣ) := by
  exact groupCohomology.cocyclesOfIsMulCocycle₂ (G := G) (M := Kˣ)
    (f := fun p : G × G => (P.multiplier p.1 p.2 : Kˣ))
    (by simpa using (P.multiplier_isMulCocycle₂ (G := G) (V := V)))

@[simp] theorem multiplierToCocycles₂_apply (P : ProjectiveRepresentation K G V)
    (g h : G) :
    (multiplierToCocycles₂ (G := G) (K := K) (V := V) P) (g, h) = P.multiplier g h :=
  rfl

/-- The multiplier class in low-degree cohomology. -/
noncomputable def multiplierClass (P : ProjectiveRepresentation K G V) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction G Kˣ) :=
  groupCohomology.H2π _ (P.multiplierToCocycles₂ (G := G) (K := K) (V := V))

@[simp] theorem multiplierClass_apply (P : ProjectiveRepresentation K G V) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction G Kˣ) (P.multiplierToCocycles₂ (G := G)
      (K := K) (V := V)) = P.multiplierClass (G := G) (K := K) (V := V) :=
  rfl

/-- The projective class vanishes exactly when the cocycle is a coboundary. -/
theorem multiplierClass_eq_zero_iff_mem_coboundaries₂ (P : ProjectiveRepresentation K G V) :
    P.multiplierClass (G := G) (K := K) (V := V) = 0 ↔
      ⇑(P.multiplierToCocycles₂ (G := G) (K := K) (V := V)) ∈
        groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G Kˣ) := by
  simpa [multiplierClass] using
    (groupCohomology.H2π_eq_zero_iff
      (A := Rep.ofMulDistribMulAction G Kˣ)
      (x := P.multiplierToCocycles₂ (G := G) (K := K) (V := V)))

/-- The projective class vanishes exactly when the multiplier is a multiplicative coboundary. -/
theorem multiplierClass_eq_zero_iff_isMulCoboundary₂ (P : ProjectiveRepresentation K G V) :
    P.multiplierClass (G := G) (K := K) (V := V) = 0 ↔
      groupCohomology.IsMulCoboundary₂
        (f := fun p : G × G => (P.multiplier p.1 p.2 : Kˣ)) := by
  constructor
  · intro h
    have hm :
        ⇑(P.multiplierToCocycles₂ (G := G) (K := K) (V := V)) ∈
          groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G Kˣ) :=
      (multiplierClass_eq_zero_iff_mem_coboundaries₂ (P := P)).mp h
    exact groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂
      (f := fun p : G × G => (P.multiplier p.1 p.2 : Kˣ))
      hm
  · intro h
    refine (multiplierClass_eq_zero_iff_mem_coboundaries₂ (P := P)).mpr ?_
    exact
      (groupCohomology.coboundariesOfIsMulCoboundary₂
        (f := fun p : G × G => (P.multiplier p.1 p.2 : Kˣ)) h).2

end CocycleBridgeLowDegree

/-- A genuine representation is a projective representation with trivial multiplier. -/
def ofLinearHom (ρ : G →* (V ≃ₗ[k] V)) : ProjectiveRepresentation k G V where
  toLinearEquiv := ρ
  multiplier := fun _ _ ↦ 1
  map_one := by
    ext x
    exact congrArg (fun e : V ≃ₗ[k] V => e x) ρ.map_one
  map_mul := by
    intro g h x
    change (ρ (g * h)) x = (1 : k) • (ρ g) ((ρ h) x)
    rw [one_smul]
    exact congrArg (fun e : V ≃ₗ[k] V => e x) (ρ.map_mul g h)
  cocycle := by
    intro g h l
    simp
  one_left := by
    intro g
    simp
  one_right := by
    intro g
    simp

@[simp] theorem ofLinearHom_multiplier (ρ : G →* (V ≃ₗ[k] V)) (g h : G) :
    (ofLinearHom (k := k) (G := G) (V := V) ρ).multiplier g h = 1 :=
  rfl

@[simp] theorem ofLinearHom_toLinearEquiv (ρ : G →* (V ≃ₗ[k] V)) :
    (ofLinearHom (k := k) (G := G) (V := V) ρ).toLinearEquiv = ρ :=
  rfl

section CocycleBridgeLowDegree

variable {G : Type} [Group G]
variable {K : Type} [Field K]
variable {V : Type} [AddCommMonoid V] [Module K V]

@[simp] theorem ofLinearHom_multiplierToCocycles₂ (ρ : G →* (V ≃ₗ[K] V)) :
    multiplierToCocycles₂ (G := G) (K := K) (V := V) (ofLinearHom (k := K) (G := G) (V := V) ρ)
      = 0 := by
  ext g h
  change Additive.ofMul (1 : Kˣ) = 0
  simp

@[simp] theorem ofLinearHom_multiplierClass (ρ : G →* (V ≃ₗ[K] V)) :
    multiplierClass (G := G) (K := K) (V := V) (ofLinearHom (k := K) (G := G) (V := V) ρ) = 0 := by
  simp [multiplierClass, ofLinearHom_multiplierToCocycles₂]

end CocycleBridgeLowDegree

/-- A projective representation with trivial multiplier gives a genuine action on points. -/
def act (P : ProjectiveRepresentation k G V) : G → V → V :=
  fun g => P g

end ProjectiveRepresentation

namespace ProjectiveRepresentation

section ProjectivizationAction

variable {K G V : Type*}
  [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]

/--
The induced action on projective space.

This is the key geometric output of a projective representation: the scalar
defect is invisible after passing to rays.
-/
def projectivizationMap (P : ProjectiveRepresentation K G V) :
    G → ℙ K V → ℙ K V :=
  fun g => Projectivization.map (K := K) (V := V) (L := K) (W := V)
    (σ := RingHom.id K) (P.toLinearEquiv g).toLinearMap
    (LinearEquiv.injective (P.toLinearEquiv g))

@[simp] theorem projectivizationMap_mk (P : ProjectiveRepresentation K G V)
    (g : G) (v : V) (hv : v ≠ 0) :
    P.projectivizationMap g (Projectivization.mk K v hv) =
      Projectivization.mk (K := K) (V := V) (P.toLinearEquiv g v)
        ((P.toLinearEquiv g).map_ne_zero_iff.mpr hv) := by
  rfl

theorem projectivizationMap_one (P : ProjectiveRepresentation K G V) :
    P.projectivizationMap 1 = id := by
  ext ⟨v, hv⟩
  simp [projectivizationMap, P.map_one]

theorem projectivizationMap_mul (P : ProjectiveRepresentation K G V)
    (g h : G) :
    P.projectivizationMap (g * h) =
      P.projectivizationMap g ∘ P.projectivizationMap h := by
  ext ⟨v, hv⟩
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨P.multiplier g h, ?_⟩
  exact (P.map_mul_apply g h v).symm

/-- The projective representation induces a genuine monoid action on projective space. -/
def projectivizationAction (P : ProjectiveRepresentation K G V) : G →* Function.End (ℙ K V) where
  toFun := P.projectivizationMap
  map_one' := by
    exact P.projectivizationMap_one
  map_mul' := P.projectivizationMap_mul

end ProjectivizationAction

section CentralExtension

variable {K G V : Type}
  [Group G] [Field K] [AddCommGroup V] [Module K V]

local instance : MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul := by
    intro g h x
    rfl
  one_smul := by
    intro x
    rfl
  smul_mul := by
    intro g x y
    rfl
  smul_one := by
    intro g
    rfl

/--
The cocycle extension attached to a projective representation.

-/
structure centralExtension (P : ProjectiveRepresentation K G V) where
  fst : G
  snd : Kˣ

namespace centralExtension

variable (P : ProjectiveRepresentation K G V)

instance (priority := 1001) : Mul (P.centralExtension) where
  mul x y := ⟨x.1 * y.1, x.2 * y.2 * P.multiplier x.1 y.1⟩

instance : One (P.centralExtension) where
  one := ⟨1, 1⟩

instance : Inhabited (P.centralExtension) := ⟨1⟩

@[simp] theorem mul_fst (x y : P.centralExtension) : (x * y).1 = x.1 * y.1 := rfl
@[simp] theorem mul_snd (x y : P.centralExtension) :
    (x * y).2 = x.2 * y.2 * P.multiplier x.1 y.1 := rfl
@[simp] theorem one_fst : (1 : P.centralExtension).1 = (1 : G) := rfl
@[simp] theorem one_snd : (1 : P.centralExtension).2 = (1 : Kˣ) := rfl

@[ext]
theorem ext {x y : P.centralExtension} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

instance : Monoid (P.centralExtension) where
  mul := (· * ·)
  one := 1
  mul_assoc x y z := by
    cases x with
    | mk g a =>
    cases y with
    | mk h b =>
    cases z with
    | mk l c =>
      ext
      · change (g * h) * l = g * (h * l)
        exact mul_assoc g h l
      · have hunits :
          (({ fst := g, snd := a } : P.centralExtension) *
            ({ fst := h, snd := b } : P.centralExtension) *
            ({ fst := l, snd := c } : P.centralExtension)).snd =
          (({ fst := g, snd := a } : P.centralExtension) *
            (({ fst := h, snd := b } : P.centralExtension) *
              ({ fst := l, snd := c } : P.centralExtension))).snd := by
          simp [mul_snd, mul_assoc, mul_left_comm, mul_comm, P.cocycle]
        exact congrArg (fun u : Kˣ => (u : K)) hunits
  one_mul x := by
    cases x with
    | mk g a =>
      ext
      · change 1 * g = g
        exact one_mul g
      · simp
  mul_one x := by
    cases x with
    | mk g a =>
      ext
      · change g * 1 = g
        exact mul_one g
      · simp

/-- The extension projects to the original group. -/
def proj : P.centralExtension →* G where
  toFun := fun x => x.1
  map_one' := rfl
  map_mul' := by
    intro x y
    rfl

/-- A projective representation lifts to an honest representation of the central extension. -/
def liftToCentralExtension : P.centralExtension →* (V ≃ₗ[K] V) where
  toFun := fun x => x.2⁻¹ • P.toLinearEquiv x.1
  map_one' := by
    ext v
    simp
  map_mul' := by
    intro x y
    cases x with
    | mk g a =>
    cases y with
    | mk h b =>
      ext v
      simp [P.map_mul_apply, smul_smul, mul_assoc, mul_left_comm, mul_comm]

@[simp] theorem liftToCentralExtension_apply (x : P.centralExtension) :
    centralExtension.liftToCentralExtension (P := P) x = x.2⁻¹ • P.toLinearEquiv x.1 := rfl

theorem liftToCentralExtension_proj (x : P.centralExtension) :
    centralExtension.proj (P := P) x = x.1 := rfl

theorem proj_surjective : Function.Surjective (centralExtension.proj (P := P)) := by
  intro g
  exact ⟨⟨g, 1⟩, rfl⟩

/-- The kernel of the projection consists exactly of the scalar units in the second coordinate. -/
theorem proj_eq_one_iff (x : P.centralExtension) :
    centralExtension.proj (P := P) x = 1 ↔ x.1 = 1 := by
  rfl

/-- Any element in the kernel of the projection is a scalar kernel generator. -/
theorem proj_eq_one_exists (x : P.centralExtension) (hx : centralExtension.proj (P := P) x = 1) :
    ∃ u : Kˣ, x = ⟨1, u⟩ := by
  cases x with
  | mk g a =>
    simp [centralExtension.proj] at hx
    subst hx
    exact ⟨a, rfl⟩

/-- Kernel generators commute with every element of the extension. -/
theorem kernel_isCentral (u : Kˣ) (x : P.centralExtension) :
    ⟨1, u⟩ * x = x * ⟨1, u⟩ := by
  cases x with
  | mk g a =>
    ext <;> simp [mul_comm]

/-- The honest linear case gives a split central extension. -/
def ofLinearHomSection (ρ : G →* (V ≃ₗ[K] V)) :
    G →* (centralExtension (P := ofLinearHom (k := K) (G := G) (V := V) ρ)) where
  toFun := fun g => ⟨g, 1⟩
  map_one' := rfl
  map_mul' := by
    intro g h
    apply centralExtension.ext
    · rfl
    · change (1 : Kˣ) = 1 * 1 * 1
      simp

@[simp] theorem ofLinearHomSection_apply (ρ : G →* (V ≃ₗ[K] V)) (g : G) :
    ofLinearHomSection (G := G) (V := V) ρ g = ⟨g, 1⟩ :=
  rfl

@[simp] theorem ofLinearHomSection_proj (ρ : G →* (V ≃ₗ[K] V)) (g : G) :
    centralExtension.proj (P := ofLinearHom (k := K) (G := G) (V := V) ρ)
      (ofLinearHomSection (G := G) (V := V) ρ g) = g :=
  rfl

@[simp] theorem ofLinearHomSection_lift (ρ : G →* (V ≃ₗ[K] V)) (g : G) :
    centralExtension.liftToCentralExtension (P := ofLinearHom (k := K) (G := G) (V := V) ρ)
      (ofLinearHomSection (G := G) (V := V) ρ g) = ρ g := by
  ext v
  change (1 : Kˣ)⁻¹ • ρ g v = ρ g v
  simp

/-- The multiplier class vanishes when the cocycle extension admits a splitting section. -/
theorem multiplierClass_eq_zero_exists_splitSection
    (P : ProjectiveRepresentation K G V) :
    P.multiplierClass (G := G) (K := K) (V := V) = 0 →
      ∃ s : G →* P.centralExtension,
        Function.RightInverse s (centralExtension.proj (P := P)) := by
  intro h
  rcases (multiplierClass_eq_zero_iff_isMulCoboundary₂ (P := P)).mp h with ⟨x, hx⟩
  have hx1 : x 1 = 1 := by
    have h := hx 1 1
    simpa [ProjectiveRepresentation.one_left, ProjectiveRepresentation.one_right] using h
  refine ⟨
    { toFun := fun g => ⟨g, (x g)⁻¹⟩
      map_one' := by
        apply centralExtension.ext <;> simp [hx1]
      map_mul' := by
        intro g h
        apply centralExtension.ext
        · rfl
        · have h1 : x g * x h * (x (g * h))⁻¹ = P.multiplier g h := by
            have := hx g h
            simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
          have h2 : x g * x h = P.multiplier g h * x (g * h) := by
            exact (mul_inv_eq_iff_eq_mul).mp h1
          have h3 := congrArg Inv.inv h2
          have h4 := congrArg (fun z : Kˣ => z * P.multiplier g h) h3
          simpa [mul_comm, mul_left_comm, mul_assoc] using h4.symm }, ?_⟩
  intro g
  rfl

/-- A splitting section forces the multiplier class to vanish. -/
theorem multiplierClass_eq_zero_of_exists_splitSection
    (P : ProjectiveRepresentation K G V) :
    (∃ s : G →* P.centralExtension,
      Function.RightInverse s (centralExtension.proj (P := P))) →
    P.multiplierClass (G := G) (K := K) (V := V) = 0 := by
  intro h
  rcases h with ⟨s, hs⟩
  have hhx : ∀ g h : G,
      (s (g * h)).2 = (s g).2 * (s h).2 * P.multiplier (s g).1 (s h).1 := by
    intro g h
    have hmul := congrArg centralExtension.snd (s.map_mul g h)
    rw [centralExtension.mul_snd] at hmul
    exact hmul
  have hm : groupCohomology.IsMulCoboundary₂
      (f := fun p : G × G => (P.multiplier p.1 p.2 : Kˣ)) := by
    refine ⟨fun g => (s g).2⁻¹, ?_⟩
    intro g h
    have hg' : (s g).1 = g := by simpa [centralExtension.proj] using hs g
    have hh' : (s h).1 = h := by simpa [centralExtension.proj] using hs h
    have hsnd0 : (s (g * h)).2 = (s g).2 * (s h).2 * P.multiplier (s g).1 (s h).1 :=
      hhx g h
    have hsnd : (s (g * h)).2 = (s g).2 * (s h).2 * P.multiplier g h := by
      rwa [hg', hh'] at hsnd0
    have h1 : (s h).2⁻¹ * (s (g * h)).2 * (s g).2⁻¹ = P.multiplier g h := by
      rw [hsnd]
      simp [mul_comm, mul_assoc]
    simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h1
  exact (multiplierClass_eq_zero_iff_isMulCoboundary₂ (P := P)).mpr hm

/-- The multiplier class vanishes exactly when the cocycle extension splits. -/
theorem multiplierClass_eq_zero_iff_exists_splitSection
    (P : ProjectiveRepresentation K G V) :
    P.multiplierClass (G := G) (K := K) (V := V) = 0 ↔
      ∃ s : G →* P.centralExtension,
        Function.RightInverse s (centralExtension.proj (P := P)) := by
  constructor
  · exact multiplierClass_eq_zero_exists_splitSection (P := P)
  · exact multiplierClass_eq_zero_of_exists_splitSection (P := P)

end centralExtension

end CentralExtension

/-- Concrete non-parametric witness for `centralExtension`. -/
noncomputable def trivialCentralExtension : centralExtension trivialProjectiveRepresentation :=
  ⟨(), 1⟩

end ProjectiveRepresentation

namespace ProjectiveRepresentation

section PGL

variable {K G V : Type*}
  [Group G]
  [Field K] [AddCommGroup V] [Module K V]

def scalarEquiv : Kˣ →* (V ≃ₗ[K] V) where
  toFun a := a • LinearEquiv.refl K V
  map_one' := by
    ext v
    simp
  map_mul' a b := by
    ext v
    simp [smul_smul, mul_comm]

/-- Two linear equivalences are projectively equivalent if they differ by a scalar. -/
def projectiveEquivSetoid : Setoid (V ≃ₗ[K] V) where
  r e f := ∃ a : Kˣ, f = a • e
  iseqv := by
    constructor
    · intro e
      refine ⟨1, ?_⟩
      ext v
      simp
    · intro e f h
      rcases h with ⟨a, rfl⟩
      refine ⟨a⁻¹, ?_⟩
      ext v
      simp [smul_smul]
    · intro e f g h₁ h₂
      rcases h₁ with ⟨a, rfl⟩
      rcases h₂ with ⟨b, rfl⟩
      refine ⟨b * a, ?_⟩
      ext v
      simp [smul_smul, mul_comm]

/-- The projective linear group as a quotient by scalar equivalence. -/
abbrev PGL := Quotient (projectiveEquivSetoid (K := K) (V := V))

/-- The identity projective linear map. -/
instance : One (PGL (K := K) (V := V)) where
  one := Quotient.mk _ (1 : V ≃ₗ[K] V)

/-- Projective linear maps compose. -/
instance : Mul (PGL (K := K) (V := V)) where
  mul := Quotient.map₂ (· * ·)
    (by
      intro e₁ e₂ he f₁ f₂ hf
      rcases he with ⟨a, rfl⟩
      rcases hf with ⟨b, rfl⟩
      refine ⟨b * a, ?_⟩
      ext v
      simp [smul_smul, mul_comm])

instance : Inv (PGL (K := K) (V := V)) where
  inv := Quotient.map LinearEquiv.symm (by
    intro e f h
    rcases h with ⟨a, rfl⟩
    refine ⟨a⁻¹, ?_⟩
    ext v
    simp)

instance : Group (PGL (K := K) (V := V)) where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro e f g
    rfl
  one_mul := by
    intro x
    refine Quotient.inductionOn x ?_
    intro e
    rfl
  mul_one := by
    intro x
    refine Quotient.inductionOn x ?_
    intro e
    rfl
  inv_mul_cancel := by
    intro x
    refine Quotient.inductionOn x ?_
    intro e
    change Quotient.mk _ (e.symm * e) = Quotient.mk _ 1
    have he : e.symm * e = (1 : V ≃ₗ[K] V) := by
      change e⁻¹ * e = 1
      exact inv_mul_cancel e
    rw [he]

/-- The canonical quotient map to `PGL`. -/
def toPGL : (V ≃ₗ[K] V) → PGL (K := K) (V := V) :=
  Quotient.mk _

/-- The canonical quotient map into `PGL` is a monoid homomorphism. -/
def toPGLHom : (V ≃ₗ[K] V) →* PGL (K := K) (V := V) where
  toFun := toPGL (K := K) (V := V)
  map_one' := rfl
  map_mul' := by
    intro e f
    rfl

/-- The quotient acts on projective space. -/
def pglAction : PGL (K := K) (V := V) → ℙ K V → ℙ K V :=
  Quotient.lift
    (fun e => Projectivization.map e.toLinearMap e.injective)
    (by
      intro e f h
      rcases h with ⟨a, rfl⟩
      funext p
      refine Quotient.inductionOn p ?_
      intro v
      delta Projectivization.map
      apply Quotient.sound
      refine ⟨a⁻¹, ?_⟩
      dsimp
      have hmul : ((a⁻¹ : K) * (a : K)) = 1 := by
        simp
      rw [Units.smul_def, smul_smul]
      simp)

/-- The quotient action agrees with the usual action of a chosen representative. -/
theorem pglAction_mk (e : V ≃ₗ[K] V) :
    pglAction (K := K) (V := V) (toPGL (K := K) (V := V) e)
      = Projectivization.map e.toLinearMap e.injective :=
  rfl

/-- Scalar representatives act trivially on projective space. -/
theorem pglAction_scalar (a : Kˣ) :
    pglAction (K := K) (V := V) (toPGL (K := K) (V := V) (a • LinearEquiv.refl K V)) = id := by
  funext p
  refine Quotient.inductionOn p ?_
  intro v
  simp
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  refine ⟨a, ?_⟩
  simp

/-- Composition of representatives is reflected by the quotient action. -/
theorem pglAction_comp (e f : V ≃ₗ[K] V) :
    pglAction (K := K) (V := V) (toPGL (K := K) (V := V) (e.trans f))
      = pglAction (K := K) (V := V) (toPGL (K := K) (V := V) f) ∘
          pglAction (K := K) (V := V) (toPGL (K := K) (V := V) e) := by
  funext p
  refine Quotient.inductionOn p ?_
  intro v
  exact congrArg (fun q => q ⟦v⟧)
    (Projectivization.map_comp (f := e.toLinearMap) (hf := e.injective)
      (g := f.toLinearMap) (hg := f.injective))

/-- Multiplication in the projective linear group acts by composition on
projective space. -/
theorem pglAction_mul (g h : PGL (K := K) (V := V)) :
    pglAction (K := K) (V := V) (g * h) =
      pglAction (K := K) (V := V) g ∘ pglAction (K := K) (V := V) h := by
  refine Quotient.inductionOn₂ g h ?_
  intro e f
  change pglAction (K := K) (V := V) (toPGL (K := K) (V := V) (e * f)) = _
  rw [LinearEquiv.mul_eq_trans]
  exact pglAction_comp f e

/-- The identity projective transformation acts identically. -/
theorem pglAction_one :
    pglAction (K := K) (V := V) (1 : PGL (K := K) (V := V)) = id := by
  funext p
  refine Quotient.inductionOn p ?_
  intro v
  rfl

/-- The projective linear quotient is a genuine symmetry group of projective
space, with the action induced by its linear representatives. -/
instance : MulAction (PGL (K := K) (V := V)) (ℙ K V) where
  smul := pglAction (K := K) (V := V)
  one_smul p := by
    change pglAction (K := K) (V := V) (1 : PGL (K := K) (V := V)) p = p
    rw [pglAction_one]
    rfl
  mul_smul g h p := by
    change pglAction (K := K) (V := V) (g * h) p =
      pglAction (K := K) (V := V) g (pglAction (K := K) (V := V) h p)
    rw [pglAction_mul]
    rfl

/-- Honest linear equivalences act on projective space through their `PGL` image. -/
theorem pglAction_toPGLHom (e : V ≃ₗ[K] V) :
    pglAction (K := K) (V := V) (toPGLHom (K := K) (V := V) e)
      = Projectivization.map e.toLinearMap e.injective :=
  rfl

end PGL

end ProjectiveRepresentation

/-- Rotor cocycles are ordinary projective cocycles with rotor-valued target. -/
abbrev RotorCocycle
    (Γ X R : Type*)
    [Group Γ] [MulAction Γ X] [Group R] :=
  ProjectiveRotorCocycle Γ X R

/-- The lifted state/carrier action is projective over a genuine base action. -/
abbrev ProjectiveModularActionLift
    (Γ X R : Type*)
    [Group Γ] [MulAction Γ X] [Group R] :=
  ProjectiveRotorCocycle Γ X R

/--
The base action is genuine.

This is the only place where the group law acts on the base space directly.
The projective anomaly belongs to the lifted carrier, not to the base action.
-/
theorem baseAction_is_genuine
    {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (g h : Γ) (x : X) :
    (g * h) • x = g • (h • x) := by
  simpa using mul_smul g h x

/--
At a fixed point of the action, a cocycle restricts to an honest homomorphism
from the stabilizer subgroup into the rotor group.
-/
def extractStabilizerHom
    {Γ X R : Type*}
    [Group Γ] [MulAction Γ X] [Group R]
    (C : ProjectiveRotorCocycle Γ X R)
    (x : X)
    (stab : Subgroup Γ)
    (h_stab : ∀ γ ∈ stab, γ • x = x) :
    stab →* R where
  toFun γ := C (γ : Γ) x
  map_one' := by
    exact C.map_one x
  map_mul' γ δ := by
    have h_fixed : ((δ : Γ) • x) = x := h_stab (δ : Γ) δ.property
    simp only [Subgroup.coe_mul, C.map_mul (γ : Γ) (δ : Γ) x, h_fixed]

/--
A projective Krein-style carrier.

`Op` is the carrier operator monoid.
`R` is the phase/rotor group.
The cocycle records the anomaly in the lifted action.
-/
structure KreinProjectiveCarrier
    (Γ X R Op : Type*)
    [Group Γ] [MulAction Γ X] [Group R] [Monoid Op] where
  cocycle : ProjectiveRotorCocycle Γ X R
  phase : R →* Units Op
  op : Γ → X → Op
  KreinPreserving : Op → Prop
  op_preserves : ∀ g x, KreinPreserving (op g x)
  op_one : ∀ x, op 1 x = 1
  op_mul :
    ∀ g h x,
      op (g * h) x =
        (((phase (cocycle g (h • x)) : Units Op) : Op)
          * op g (h • x) * op h x)

/-- Concrete non-parametric witness for `KreinProjectiveCarrier`. -/
def trivialKreinProjectiveCarrier : KreinProjectiveCarrier Unit Unit Unit ℝ where
  cocycle := trivialProjectiveRotorCocycle
  phase := 1
  op _ _ := 1
  KreinPreserving x := x = 1
  op_preserves _ _ := rfl
  op_one _ := rfl
  op_mul _ _ _ := by simp

namespace KreinProjectiveCarrier

variable
    {Γ X R Op : Type*}
    [Group Γ] [MulAction Γ X] [Group R] [Monoid Op]

theorem projective_comp
    (K : KreinProjectiveCarrier Γ X R Op)
    (g h : Γ) (x : X) :
    K.op (g * h) x =
      (((K.phase (K.cocycle g (h • x)) : Units Op) : Op)
        * K.op g (h • x) * K.op h x) :=
  K.op_mul g h x

end KreinProjectiveCarrier

/-! ## R2.1 Freed ↔ Projective Geometry of Counting Bridges -/

section FreedCohomologyBridge

local instance freedTrivialUnitsMulDistribMulAction
    (G : Type) [Group G] (K : Type) [Field K] : MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- Every Freed normalized 2-cocycle `NormTwoCocycle G K` satisfies Mathlib's
    `groupCohomology.IsMulCocycle₂` for the trivial `G`-action on `Kˣ`. -/
theorem normTwoCocycle_isMulCocycle₂
    {G : Type} [Group G] {K : Type} [Field K]
    (α : FreedProjectiveAnomalyBridge.NormTwoCocycle G K) :
    groupCohomology.IsMulCocycle₂ (fun p : G × G => α.c p.1 p.2) := by
  intro g h l
  change α.c (g * h) l * α.c g h = α.c h l * α.c g (h * l)
  rw [mul_comm (α.c (g * h) l) (α.c g h)]
  exact α.cocycle g h l

/-- Canonical cohomology class `[α] ∈ H²(G; Kˣ)` attached to a Freed `NormTwoCocycle G K`. -/
noncomputable def normTwoCocycleToH2
    {G : Type} [Group G] {K : Type} [Field K]
    (α : FreedProjectiveAnomalyBridge.NormTwoCocycle G K) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction G Kˣ) :=
  groupCohomology.H2π _
    (groupCohomology.cocyclesOfIsMulCocycle₂ (G := G) (M := Kˣ)
      (f := fun p : G × G => α.c p.1 p.2)
      (normTwoCocycle_isMulCocycle₂ α))

/-- A Freed 2-cocycle `α` vanishes in `groupCohomology.H2` **iff** its central
    extension `CentralExt G K α` admits a group-homomorphism splitting.

    **Finite-dimensional scope boundary:** This equivalence is purely algebraic for
    finite/discrete group actions with scalar `Kˣ` fibers, without analytic continuity
    or infinite-dimensional Fredholm bundle assumptions. -/
theorem normTwoCocycleToH2_eq_zero_iff_splitting
    {G : Type} [Group G] {K : Type} [Field K]
    (α : FreedProjectiveAnomalyBridge.NormTwoCocycle G K) :
    normTwoCocycleToH2 α = 0 ↔
      ∃ s : G →* FreedProjectiveAnomalyBridge.CentralExt G K α,
        ∀ g : G, FreedProjectiveAnomalyBridge.CentralExt.proj (s g) = g := by
  rw [FreedProjectiveAnomalyBridge.splitting_iff_coboundary α]
  have hmem :
      normTwoCocycleToH2 α = 0 ↔
        ⇑(groupCohomology.cocyclesOfIsMulCocycle₂ (G := G) (M := Kˣ)
            (f := fun p : G × G => α.c p.1 p.2) (normTwoCocycle_isMulCocycle₂ α)) ∈
          groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G Kˣ) := by
    simpa [normTwoCocycleToH2] using
      (groupCohomology.H2π_eq_zero_iff
        (A := Rep.ofMulDistribMulAction G Kˣ)
        (x := groupCohomology.cocyclesOfIsMulCocycle₂ (G := G) (M := Kˣ)
          (f := fun p : G × G => α.c p.1 p.2) (normTwoCocycle_isMulCocycle₂ α)))
  rw [hmem]
  constructor
  · intro hm
    have hcob : groupCohomology.IsMulCoboundary₂ (f := fun p : G × G => α.c p.1 p.2) :=
      groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂
        (f := fun p : G × G => α.c p.1 p.2) hm
    rcases hcob with ⟨x, hx⟩
    have hx1 : x 1 = 1 := by
      have h11 := hx 1 1
      change x 1 / x (1 * 1) * x 1 = α.c 1 1 at h11
      rw [one_mul, α.one_left, div_eq_mul_inv, mul_inv_cancel, one_mul] at h11
      exact h11
    refine ⟨fun g => (x g)⁻¹, ?_, ?_⟩
    · simp [hx1]
    · intro g₁ g₂
      have h12 := hx g₁ g₂
      change x g₂ / x (g₁ * g₂) * x g₁ = α.c g₁ g₂ at h12
      rw [← h12, inv_inv, inv_inv, div_eq_mul_inv]
      ac_rfl
  · rintro ⟨lam, _, hcob⟩
    refine (groupCohomology.coboundariesOfIsMulCoboundary₂
      (f := fun p : G × G => α.c p.1 p.2) ?_).2
    refine ⟨fun g => (lam g)⁻¹, ?_⟩
    intro g h
    change (lam h)⁻¹ / (lam (g * h))⁻¹ * (lam g)⁻¹ = α.c g h
    rw [hcob g h, div_eq_mul_inv, inv_inv]
    ac_rfl

/-- Explicit `MulEquiv` identifying `ProjectiveRepresentation.centralExtension`
    with Freed's `CentralExt G K α` whenever `P.multiplier = α.c`, intertwining
    their projections to `G`. -/
def centralExtensionEquivFreed
    {K G V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (P : ProjectiveRepresentation K G V)
    (α : FreedProjectiveAnomalyBridge.NormTwoCocycle G K)
    (hmult : P.multiplier = α.c) :
    P.centralExtension ≃* FreedProjectiveAnomalyBridge.CentralExt G K α where
  toFun x := ⟨x.2, x.1⟩
  invFun y := ⟨y.g, y.z⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl
  map_mul' x y := by
    ext
    · simp [ProjectiveRepresentation.centralExtension.mul_snd, hmult,
        FreedProjectiveAnomalyBridge.CentralExt.mul_z]
    · rfl

@[simp]
theorem centralExtensionEquivFreed_proj
    {K G V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (P : ProjectiveRepresentation K G V)
    (α : FreedProjectiveAnomalyBridge.NormTwoCocycle G K)
    (hmult : P.multiplier = α.c) (x : P.centralExtension) :
    FreedProjectiveAnomalyBridge.CentralExt.proj (centralExtensionEquivFreed P α hmult x) =
      ProjectiveRepresentation.centralExtension.proj P x :=
  rfl

@[simp]
theorem centralExtensionEquivFreed_symm_proj
    {K G V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (P : ProjectiveRepresentation K G V)
    (α : FreedProjectiveAnomalyBridge.NormTwoCocycle G K)
    (hmult : P.multiplier = α.c) (y : FreedProjectiveAnomalyBridge.CentralExt G K α) :
    ProjectiveRepresentation.centralExtension.proj P
        ((centralExtensionEquivFreed P α hmult).symm y) =
      FreedProjectiveAnomalyBridge.CentralExt.proj y :=
  rfl

end FreedCohomologyBridge

section RayTransitionProbBridge

private lemma unit_smul_ray_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b : { v : H // v ≠ 0 }) (t : ℂ) (hab : (a : H) = t • (b : H)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖(a : H)‖⁻¹ • (a : H) = z • (‖(b : H)‖⁻¹ • (b : H)) := by
  have ht : t ≠ 0 := by
    intro h0
    apply a.2
    rw [hab, h0, zero_smul]
  have hnt : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have hreal : ∀ (r : ℝ) (v : H), r • v = (r : ℂ) • v :=
    fun r v => (algebraMap_smul ℂ r v).symm
  refine ⟨t / (‖t‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t), div_self hnt]
  · calc ‖(a : H)‖⁻¹ • (a : H)
        = (‖t‖ * ‖(b : H)‖)⁻¹ • (t • (b : H)) := by rw [hab, norm_smul]
      _ = (‖t‖⁻¹ * ‖(b : H)‖⁻¹) • (t • (b : H)) := by rw [mul_inv]
      _ = ((‖t‖⁻¹ * ‖(b : H)‖⁻¹ : ℝ) : ℂ) • (t • (b : H)) := hreal _ _
      _ = ((t / (‖t‖ : ℂ)) * ((‖(b : H)‖⁻¹ : ℝ) : ℂ)) • (b : H) := by
          rw [smul_smul]
          congr 1
          push_cast
          have hntC : (‖t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnt
          field_simp [hntC]
      _ = (t / (‖t‖ : ℂ)) • (((‖(b : H)‖⁻¹ : ℝ) : ℂ) • (b : H)) :=
          (smul_smul _ _ _).symm
      _ = (t / (‖t‖ : ℂ)) • (‖(b : H)‖⁻¹ • (b : H)) := by rw [← hreal]

/-- Freed §2 projective transition probability `p([ψ₀], [ψ₁])` descended to `ℙ ℂ H`
    by normalizing representatives `‖v‖⁻¹ • v`. Genuinely `ℂˣ`-invariant via
    `FreedProjectiveAnomalyBridge.projTransitionProb_phase_invariant`. -/
noncomputable def rayTransitionProb
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ℙ ℂ H → ℙ ℂ H → ℝ :=
  Projectivization.lift
    (fun v₀ =>
      Projectivization.lift
        (fun v₁ =>
          FreedProjectiveAnomalyBridge.projTransitionProb
            (‖(v₀ : H)‖⁻¹ • (v₀ : H)) (‖(v₁ : H)‖⁻¹ • (v₁ : H)))
        (fun a b t hab => by
          obtain ⟨z, hz, hnorm⟩ := unit_smul_ray_eq a b t hab
          rw [hnorm]
          simpa using
            FreedProjectiveAnomalyBridge.projTransitionProb_phase_invariant
              (‖(v₀ : H)‖⁻¹ • (v₀ : H)) (‖(b : H)‖⁻¹ • (b : H))
              (z₀ := 1) (z₁ := z) (by simp) hz))
    (fun a b t hab => by
      funext p₁
      refine Projectivization.ind (fun v₁ hv₁ => ?_) p₁
      change
        FreedProjectiveAnomalyBridge.projTransitionProb
          (‖(a : H)‖⁻¹ • (a : H)) (‖v₁‖⁻¹ • v₁) =
        FreedProjectiveAnomalyBridge.projTransitionProb
          (‖(b : H)‖⁻¹ • (b : H)) (‖v₁‖⁻¹ • v₁)
      obtain ⟨z, hz, hnorm⟩ := unit_smul_ray_eq a b t hab
      rw [hnorm]
      simpa using
        FreedProjectiveAnomalyBridge.projTransitionProb_phase_invariant
          (‖(b : H)‖⁻¹ • (b : H)) (‖v₁‖⁻¹ • v₁)
          (z₀ := z) (z₁ := 1) hz (by simp))

@[simp]
theorem rayTransitionProb_mk
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ₀ ψ₁ : H) (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0) :
    rayTransitionProb (Projectivization.mk ℂ ψ₀ h₀) (Projectivization.mk ℂ ψ₁ h₁) =
      FreedProjectiveAnomalyBridge.projTransitionProb (‖ψ₀‖⁻¹ • ψ₀) (‖ψ₁‖⁻¹ • ψ₁) :=
  rfl

theorem rayTransitionProb_unit_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ₀ ψ₁ : H} (h₀ : ‖ψ₀‖ = 1) (h₁ : ‖ψ₁‖ = 1)
    (hne₀ : ψ₀ ≠ 0) (hne₁ : ψ₁ ≠ 0) :
    rayTransitionProb (Projectivization.mk ℂ ψ₀ hne₀) (Projectivization.mk ℂ ψ₁ hne₁) =
      FreedProjectiveAnomalyBridge.projTransitionProb ψ₀ ψ₁ := by
  rw [rayTransitionProb_mk, h₀, h₁, inv_one, one_smul, one_smul]

theorem rayTransitionProb_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p₀ p₁ : ℙ ℂ H) : 0 ≤ rayTransitionProb p₀ p₁ := by
  refine Projectivization.ind (fun ψ₀ h₀ => ?_) p₀
  refine Projectivization.ind (fun ψ₁ h₁ => ?_) p₁
  rw [rayTransitionProb_mk]
  exact FreedProjectiveAnomalyBridge.projTransitionProb_nonneg _ _

theorem rayTransitionProb_le_one
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p₀ p₁ : ℙ ℂ H) : rayTransitionProb p₀ p₁ ≤ 1 := by
  refine Projectivization.ind (fun ψ₀ h₀ => ?_) p₀
  refine Projectivization.ind (fun ψ₁ h₁ => ?_) p₁
  rw [rayTransitionProb_mk]
  apply FreedProjectiveAnomalyBridge.projTransitionProb_le_one
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₁)]

end RayTransitionProbBridge

section ProjectiveCountingAndDoubleCoverBridge

/-- Projective Bloch vector map `ℂℙ¹ → S² ⊂ ℝ³`, genuinely well-defined modulo `ℂˣ`
    via `MajoranaSpinCoherentVietaBridge.blochVec_unit_scale_invariant`. -/
noncomputable def projectiveSpinorBloch : ℙ ℂ (Fin 2 → ℂ) → ℝ × ℝ × ℝ :=
  Projectivization.lift
    (fun v =>
      (Complex.normSq (v.1 0) + Complex.normSq (v.1 1))⁻¹ •
        MajoranaSpinCoherentVietaBridge.blochVec (v.1 0) (v.1 1))
    (fun a b t hab => by
      have ht : t ≠ 0 := by
        intro h0
        apply a.2
        rw [hab, h0, zero_smul]
      have ha0 : a.1 0 = t * b.1 0 := congrFun hab 0
      have ha1 : a.1 1 = t * b.1 1 := congrFun hab 1
      rw [ha0, ha1]
      exact MajoranaSpinCoherentVietaBridge.blochVec_unit_scale_invariant ht)

@[simp]
theorem projectiveSpinorBloch_mk (ψ : Fin 2 → ℂ) (hψ : ψ ≠ 0) :
    projectiveSpinorBloch (Projectivization.mk ℂ ψ hψ) =
      (Complex.normSq (ψ 0) + Complex.normSq (ψ 1))⁻¹ •
        MajoranaSpinCoherentVietaBridge.blochVec (ψ 0) (ψ 1) :=
  rfl

/-- On the affine chart `ψ 0 ≠ 0`, `projectiveSpinorBloch` coincides identically with
    stereographic projection `stereoS2 (ψ 1 / ψ 0)`. -/
theorem projectiveSpinorBloch_mk_eq_stereoS2 (ψ : Fin 2 → ℂ) (hψ : ψ ≠ 0) (h0 : ψ 0 ≠ 0) :
    projectiveSpinorBloch (Projectivization.mk ℂ ψ hψ) =
      MajoranaSpinCoherentVietaBridge.stereoS2 (ψ 1 / ψ 0) := by
  have hns_pos : 0 < Complex.normSq (ψ 0) + Complex.normSq (ψ 1) := by
    have h0pos : 0 < Complex.normSq (ψ 0) := Complex.normSq_pos.mpr h0
    linarith [Complex.normSq_nonneg (ψ 1)]
  set r : ℝ := Real.sqrt (Complex.normSq (ψ 0) + Complex.normSq (ψ 1))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hns_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hinv_ne : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := by
    simpa using inv_ne_zero hr_ne
  have hscale := MajoranaSpinCoherentVietaBridge.blochVec_unit_scale_invariant
    (c := ((r⁻¹ : ℝ) : ℂ)) (α := ψ 0) (β := ψ 1) hinv_ne
  have hr_sq : r * r = Complex.normSq (ψ 0) + Complex.normSq (ψ 1) :=
    Real.mul_self_sqrt hns_pos.le
  have hnorm1 : Complex.normSq (((r⁻¹ : ℝ) : ℂ) * ψ 0) +
      Complex.normSq (((r⁻¹ : ℝ) : ℂ) * ψ 1) = 1 := by
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add, ← hr_sq]
    field_simp [hr_pos.ne']
  rw [projectiveSpinorBloch_mk, ← hscale, hnorm1, inv_one, one_smul]
  have hratio : (((r⁻¹ : ℝ) : ℂ) * ψ 1) / (((r⁻¹ : ℝ) : ℂ) * ψ 0) = ψ 1 / ψ 0 := by
    field_simp [hr_ne, h0]
  rw [MajoranaSpinCoherentVietaBridge.blochVec_eq_stereoS2_ratio hnorm1
    (mul_ne_zero hinv_ne h0), hratio]

/-- Majorana star zero-locus predicate on `ℙ ℂ (Fin (n + 1) → ℂ)`: well-defined modulo
    `ℂˣ` scaling by homogeneity of `majoranaPoly`. -/
noncomputable def projectiveMajoranaZeroSet (n : ℕ) (z : ℂ) :
    ℙ ℂ (Fin (n + 1) → ℂ) → Prop :=
  Projectivization.lift
    (fun v => MajoranaSpinCoherentVietaBridge.majoranaPoly n v.1 z = 0)
    (fun a b t hab => by
      have ht : t ≠ 0 := by
        intro h0
        apply a.2
        rw [hab, h0, zero_smul]
      have ha : a.1 = fun k => t * b.1 k := by
        ext k
        exact congrFun hab k
      rw [ha, MajoranaSpinCoherentVietaBridge.majoranaPoly_scale_homog]
      exact propext (by simp [ht]))

/-- Every Vieta Dicke ket `vietaKet n r` is nonzero (its `0`-th coefficient is `1`). -/
theorem vietaKet_ne_zero (n : ℕ) (r : Fin n → ℂ) :
    MajoranaSpinCoherentVietaBridge.vietaKet n r ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [MajoranaSpinCoherentVietaBridge.vietaKet] at h0

/-- Projective Majorana constellation theorem: `[vietaKet n r]` vanishes at `z`
    **iff** `z` is one of the `n` Majorana roots `r i`. -/
theorem projectiveMajoranaZeroSet_vietaKet_iff (n : ℕ) (r : Fin n → ℂ) (z : ℂ) :
    projectiveMajoranaZeroSet n z
        (Projectivization.mk ℂ (MajoranaSpinCoherentVietaBridge.vietaKet n r)
          (vietaKet_ne_zero n r)) ↔
      ∃ i : Fin n, z = r i := by
  change MajoranaSpinCoherentVietaBridge.majoranaPoly n
    (MajoranaSpinCoherentVietaBridge.vietaKet n r) z = 0 ↔ _
  exact MajoranaSpinCoherentVietaBridge.majoranaPoly_vietaKet_eq_zero_iff_root n r z

/-- Winding-number parity `ZMod 2` double cover on the classifying groupoid `Bℤ`,
    recording the `(-1)^k` sign flip of `chiralYrastKet2` around a diabolical degeneracy
    while the projective density `chiralYrastProj2` remains `2π`-periodic. -/
def diabolicalDoubleCover :
    InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.DoubleCover
      (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.classifyingGroupoid (Multiplicative ℤ)) where
  φ g := ((Multiplicative.toAdd g.1 : ℤ) : ZMod 2)
  map_comp f₂ f₁ := by
    change ((Multiplicative.toAdd (f₂.1 * f₁.1) : ℤ) : ZMod 2) =
      ((Multiplicative.toAdd f₂.1 : ℤ) : ZMod 2) +
        ((Multiplicative.toAdd f₁.1 : ℤ) : ZMod 2)
    rw [toAdd_mul, Int.cast_add]

@[simp]
theorem diabolicalDoubleCover_sign_one :
    diabolicalDoubleCover.sign
        (⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩ :
          (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.classifyingGroupoid
            (Multiplicative ℤ)).Hom () ()) =
      -1 := by
  apply Units.ext
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [diabolicalDoubleCover,
    InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.DoubleCover.sign,
    InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.signOfZMod2Hom, h10]

/-- Under a single `2π`-encirclement (`k = 1`), `chiralYrastKet2` acquires the `-1`
    double-cover sign of `diabolicalDoubleCover`, while `chiralYrastProj2` is invariant. -/
theorem diabolicalDoubleCover_yrast_shift (θ : ℝ) :
    MajoranaSpinCoherentVietaBridge.chiralYrastKet2 (θ + 2 * Real.pi) =
      ((diabolicalDoubleCover.sign
        (⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩ :
          (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.classifyingGroupoid
            (Multiplicative ℤ)).Hom () ()) :
          ℂˣ) : ℂ).re •
        MajoranaSpinCoherentVietaBridge.chiralYrastKet2 θ ∧
    MajoranaSpinCoherentVietaBridge.chiralYrastProj2 (θ + 2 * Real.pi) =
      MajoranaSpinCoherentVietaBridge.chiralYrastProj2 θ := by
  rw [diabolicalDoubleCover_sign_one]
  refine ⟨?_, MajoranaSpinCoherentVietaBridge.chiralYrastProj2_add_two_pi θ⟩
  simpa using MajoranaSpinCoherentVietaBridge.chiralYrastKet2_add_two_pi θ

/-- At a fixed point `x` of a `Γ`-action, a `ZMod 2` double cover on `quotientGroupoid X Γ`
    restricts to an honest `±1 ∈ ℂˣ` character `stab →* ℂˣ` via `DoubleCover.sign`. -/
def stabilizerDoubleCoverSign
    {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (D : InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.DoubleCover
      (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ))
    (x : X) (stab : Subgroup Γ) (h_stab : ∀ γ ∈ stab, γ • x = x) :
    stab →* ℂˣ where
  toFun γ := D.sign (⟨γ.1, h_stab γ.1 γ.2⟩ :
    (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).Hom x x)
  map_one' := by
    let x₀ : (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).Obj := x
    change D.sign ((InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).id x₀) = 1
    unfold InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.DoubleCover.sign
    rw [D.map_id x₀, ofAdd_zero, map_one, map_one]
  map_mul' γ δ := by
    let x₀ : (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).Obj := x
    let fγ : (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).Hom x₀ x₀ :=
      ⟨γ.1, h_stab γ.1 γ.2⟩
    let fδ : (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).Hom x₀ x₀ :=
      ⟨δ.1, h_stab δ.1 δ.2⟩
    change D.sign ((InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ).comp fγ fδ) =
      D.sign fγ * D.sign fδ
    exact D.sign_comp fγ fδ

/-- `stabilizerDoubleCoverSign` factors identically through `DoubleCover.toSignFunctor`. -/
theorem stabilizerDoubleCoverSign_eq_toSignFunctor
    {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (D : InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.DoubleCover
      (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ))
    (x : X) (stab : Subgroup Γ) (h_stab : ∀ γ ∈ stab, γ • x = x) (γ : stab) :
    stabilizerDoubleCoverSign D x stab h_stab γ =
      D.toSignFunctor.map
        (⟨γ.1, h_stab γ.1 γ.2⟩ :
          (⟨x⟩ : InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.CatObj
            (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ)) ⟶ ⟨x⟩) :=
  rfl

/-- Promote a `ZMod 2`-valued `ProjectiveRotorCocycle` over `Γ ↺ X` to a `DoubleCover`
    on `quotientGroupoid X Γ`, matching `extractStabilizerHom` with `stabilizerDoubleCoverSign`. -/
def rotorZMod2DoubleCover
    {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (C : ProjectiveRotorCocycle Γ X (Multiplicative (ZMod 2))) :
    InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.DoubleCover
      (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.quotientGroupoid X Γ) where
  φ {x _} f := Multiplicative.toAdd (C f.1 x)
  map_comp {x y z} f₂ f₁ := by
    change Multiplicative.toAdd (C (f₂.1 * f₁.1) x) =
      Multiplicative.toAdd (C f₂.1 y) + Multiplicative.toAdd (C f₁.1 x)
    rw [C.map_mul f₂.1 f₁.1 x, f₁.2, toAdd_mul]

theorem stabilizerDoubleCoverSign_rotorZMod2_eq_extractStabilizerHom
    {Γ X : Type*} [Group Γ] [MulAction Γ X]
    (C : ProjectiveRotorCocycle Γ X (Multiplicative (ZMod 2)))
    (x : X) (stab : Subgroup Γ) (h_stab : ∀ γ ∈ stab, γ • x = x) (γ : stab) :
    stabilizerDoubleCoverSign (rotorZMod2DoubleCover C) x stab h_stab γ =
      Units.map (Int.castRingHom ℂ).toMonoidHom
        (InfoGeometry.Topology.TwistedKTheoryAndOrientifolds.signOfZMod2Hom
          (extractStabilizerHom C x stab h_stab γ)) :=
  rfl

end ProjectiveCountingAndDoubleCoverBridge

end InfoGeometry.Canonical.ProjectiveFoundation
