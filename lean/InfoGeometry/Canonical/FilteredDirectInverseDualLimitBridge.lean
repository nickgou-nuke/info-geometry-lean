/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FilteredDirectInverseColimit
import InfoGeometry.Categorical.Holonomy
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Algebraic Dual-Module Projective Limit and Colimit Readback Bridge

Promotes the algebraic dual-module diagram `dualModuleDiagram`, its projective
limit equivalence `projectiveLimitEquivDualInverseFamily`, and the universal
algebraic duality `Hom(colimit Aᵢ, R) ≃ limit Hom(Aᵢ, R)` into active `lean/`
(bridging `InfoGeometry.Canonical.FilteredDirectInverseColimit` without modifying
its staged surface).

This is strictly the algebraic universal-property duality over `[CommRing R]`.
It makes no claim about continuous duals, Hilbert adjoints, reflexivity, or
topological duality.
-/

set_option autoImplicit false

noncomputable section

namespace FilteredColimit.DualLimitBridge

open CategoryTheory
open CategoryTheory.Limits
open FilteredColimit
open FilteredColimit.InductiveCocone
open FilteredColimit.Native

universe u

variable {R : Type u} [CommRing R]
variable {I : Type u} [Preorder I]
variable {A : I → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

/-- A family of stage functionals is compatible with the inverse system dual to
`sys` when every later functional restricts to the earlier one. -/
def IsDualInverseFamily (sys : DirectInductiveSystem R I A)
    (phi : ∀ i : I, A i →ₗ[R] R) : Prop :=
  ∀ {i j : I} (hij : i ≤ j), dualInverseTransition sys hij (phi j) = phi i

/-- The projective `ModuleCat` diagram obtained by dualizing a direct system. -/
def dualModuleDiagram (sys : DirectInductiveSystem R I A) :
    Iᵒᵖ ⥤ ModuleCat.{u} R where
  obj i := ModuleCat.of R (A (Opposite.unop i) →ₗ[R] R)
  map f := ModuleCat.ofHom {
    toFun := dualInverseTransition sys (leOfHom f.unop)
    map_add' := by intro phi psi; ext x; rfl
    map_smul' := by intro r phi; ext x; rfl }
  map_id i := by
    ext phi x
    change phi (sys.f (le_refl (Opposite.unop i)) x) = phi x
    rw [sys.f_id]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext phi x
    change phi (sys.f (leOfHom (f ≫ g).unop) x) =
      phi (sys.f (leOfHom f.unop) (sys.f (leOfHom g.unop) x))
    have hcomp : sys.f (leOfHom (f ≫ g).unop) =
        sys.f (le_trans (leOfHom g.unop) (leOfHom f.unop)) := by
      congr 1
    rw [hcomp]
    exact congrArg phi
      (congrArg (fun F => F x)
        (sys.f_comp (leOfHom g.unop) (leOfHom f.unop)).symm)

/-- Compatible stage functionals are equivalent to sections of the underlying
`Type` diagram of `dualModuleDiagram`. -/
noncomputable def dualInverseFamilyEquivSections
    (sys : DirectInductiveSystem R I A) :
    { phi : ∀ i : I, A i →ₗ[R] R // IsDualInverseFamily sys phi } ≃
      (dualModuleDiagram sys ⋙ forget (ModuleCat.{u} R)).sections where
  toFun s :=
    ⟨fun i => s.val (Opposite.unop i), by
      intro i j f
      change dualInverseTransition sys (leOfHom f.unop) (s.val (Opposite.unop i)) =
        s.val (Opposite.unop j)
      exact s.property (leOfHom f.unop)⟩
  invFun s :=
    ⟨fun i => s.val (Opposite.op i), by
      intro i j hij
      apply LinearMap.ext
      intro x
      let f : Opposite.op j ⟶ Opposite.op i := (homOfLE hij).op
      have h := s.property f
      change dualInverseTransition sys (leOfHom f.unop) (s.val (Opposite.op j)) =
        s.val (Opposite.op i) at h
      have hle : leOfHom f.unop = hij := Subsingleton.elim _ _
      rw [hle] at h
      exact congrArg (fun phi => phi x) h⟩
  left_inv s := by
    apply Subtype.ext
    rfl
  right_inv s := by
    apply Subtype.ext
    rfl

/-- The carrier of the `ModuleCat` projective limit of dual modules is
equivalent to the compatible inverse family of stage functionals. -/
noncomputable def projectiveLimitEquivDualInverseFamily
    (sys : DirectInductiveSystem R I A) :
    ((limit (dualModuleDiagram sys) : ModuleCat R) : Type u) ≃
      { phi : ∀ i : I, A i →ₗ[R] R // IsDualInverseFamily sys phi } := by
  let F := dualModuleDiagram sys
  let H := F ⋙ forget (ModuleCat.{u} R)
  let e := preservesLimitIso (forget (ModuleCat.{u} R)) F
  let e₁ : ((limit F : ModuleCat R) : Type u) ≃ limit H :=
    { toFun := fun x => e.hom x
      invFun := fun x => e.inv x
      left_inv := by
        intro x
        simp
      right_inv := by
        intro x
        simp }
  exact e₁.trans ((Types.limitEquivSections H).trans
    (dualInverseFamilyEquivSections sys).symm)

/-- Evaluation of a compatible family obtained from `limit (dualModuleDiagram sys)`
matches the canonical categorical projection `limit.π`. -/
@[simp] theorem projectiveLimitEquivDualInverseFamily_apply
    (sys : DirectInductiveSystem R I A)
    (z : ((limit (dualModuleDiagram sys) : ModuleCat R) : Type u)) (i : I) :
    (projectiveLimitEquivDualInverseFamily sys z).val i =
      (limit.π (dualModuleDiagram sys) (Opposite.op i)).hom z := by
  let F := dualModuleDiagram sys
  let H := F ⋙ forget (ModuleCat.{u} R)
  let e := preservesLimitIso (forget (ModuleCat.{u} R)) F
  let e₁ : ((limit F : ModuleCat R) : Type u) ≃ limit H :=
    { toFun := fun x => e.hom x
      invFun := fun x => e.inv x
      left_inv := by intro x; simp
      right_inv := by intro x; simp }
  change (((e₁.trans ((Types.limitEquivSections H).trans
    (dualInverseFamilyEquivSections sys).symm)) z).val i) = _
  rw [Equiv.trans_apply, Equiv.trans_apply]
  change ((Types.limitEquivSections H) (e₁ z)).val (Opposite.op i) = _
  rw [Types.limitEquivSections_apply]
  exact congrArg (fun f => f z) (preservesLimitIso_hom_π
    (G := forget (ModuleCat.{u} R)) (F := F) (Opposite.op i))

/-- Scalar-linear map into `limit (dualModuleDiagram sys)` determined by a
compatible family of stage functionals. -/
noncomputable def dualInverseFamilyToProjectiveLimit
    {sys : DirectInductiveSystem R I A}
    (phi : ∀ i : I, A i →ₗ[R] R)
    (hphi : IsDualInverseFamily sys phi) :
    ModuleCat.of R R ⟶ limit (dualModuleDiagram sys) := by
  let legs : (Functor.const (Iᵒᵖ)).obj (ModuleCat.of R R) ⟶
      dualModuleDiagram sys :=
      { app := fun i => ModuleCat.ofHom {
          toFun := fun r => r • phi (Opposite.unop i)
          map_add' := by intro r s; ext x; simp [add_mul]
          map_smul' := by intro r s; ext x; simp [mul_assoc] }
        naturality := by
          intro i j f
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro r
          let r' : R := r
          have h := congrArg (fun q : A (Opposite.unop j) →ₗ[R] R => r' • q)
            (hphi (leOfHom f.unop))
          change r' • phi (Opposite.unop j) =
            dualInverseTransition sys (leOfHom f.unop) (r' • phi (Opposite.unop i))
          exact h.symm }
  exact limit.lift (dualModuleDiagram sys) ⟨ModuleCat.of R R, legs⟩

/-- The stage functional obtained by evaluating `dualInverseFamilyToProjectiveLimit`
at `1` and projecting to stage `i`. -/
noncomputable def dualInverseFamilyToProjectiveLimitStageFunctional
    {sys : DirectInductiveSystem R I A}
    (phi : ∀ i : I, A i →ₗ[R] R)
    (hphi : IsDualInverseFamily sys phi) (i : I) : A i →ₗ[R] R :=
  (dualInverseFamilyToProjectiveLimit (sys := sys) phi hphi ≫
    limit.π (dualModuleDiagram sys) (Opposite.op i)).hom (1 : R)

/-- Evaluating the scalar-to-limit morphism at `1` and projecting to stage `i`
recovers `phi i`. -/
@[simp] theorem dualInverseFamilyToProjectiveLimit_stage
    {sys : DirectInductiveSystem R I A}
    (phi : ∀ i : I, A i →ₗ[R] R)
    (hphi : IsDualInverseFamily sys phi) (i : I) (x : A i) :
    dualInverseFamilyToProjectiveLimitStageFunctional (sys := sys) phi hphi i x = phi i x := by
  simp only [dualInverseFamilyToProjectiveLimitStageFunctional,
    dualInverseFamilyToProjectiveLimit, limit.lift_π]
  change ((1 : R) • phi i) x = phi i x
  simp

/-- Descend a compatible family of stage functionals to the native `ModuleCat`
filtered colimit. -/
noncomputable def dualInverseFamilyColimitMap
    (sys : DirectInductiveSystem R I A)
    (phi : ∀ i : I, A i →ₗ[R] R)
    (hphi : IsDualInverseFamily sys phi) :
    colimit (Native.moduleDiagram sys) ⟶ ModuleCat.of R R := by
  let c : InductiveCocone R sys (A_inf := R) :=
    InductiveCocone.mk phi (by
      intro i j hij
      exact LinearMap.ext fun x => congrArg (fun f => f x) (hphi hij))
  exact Native.descendModuleCocone sys c

/-- The descended colimit functional agrees with `phi i` on stage `i`. -/
@[simp] theorem dualInverseFamilyColimitMap_stage
    (sys : DirectInductiveSystem R I A)
    (phi : ∀ i : I, A i →ₗ[R] R)
    (hphi : IsDualInverseFamily sys phi) (i : I) (x : A i) :
    (dualInverseFamilyColimitMap sys phi hphi).hom
      ((colimit.ι (Native.moduleDiagram sys) i).hom x) = phi i x := by
  let c : InductiveCocone R sys (A_inf := R) :=
    InductiveCocone.mk phi (by
      intro i j hij
      exact LinearMap.ext fun x => congrArg (fun f => f x) (hphi hij))
  have h := Native.moduleColimit_desc_stage sys c i
  exact congrArg (fun f => f x) h

/-- Algebraic universal duality between `ModuleCat` morphisms out of the inductive
colimit and compatible inverse families of stage functionals. -/
noncomputable def colimitHomEquivDualInverseFamily
    (sys : DirectInductiveSystem R I A) :
    (colimit (Native.moduleDiagram sys) ⟶ ModuleCat.of R R) ≃
      { phi : ∀ i : I, A i →ₗ[R] R // IsDualInverseFamily sys phi } where
  toFun f :=
    ⟨fun i => (colimit.ι (Native.moduleDiagram sys) i ≫ f).hom, by
      intro i j hij
      apply LinearMap.ext
      intro x
      have hw : (Native.moduleDiagram sys).map (homOfLE hij) ≫
          colimit.ι (Native.moduleDiagram sys) j =
          colimit.ι (Native.moduleDiagram sys) i :=
        colimit.w (Native.moduleDiagram sys) (homOfLE hij)
      exact congrArg (fun g => (g ≫ f).hom x) hw⟩
  invFun s := dualInverseFamilyColimitMap sys s.val s.property
  left_inv f := by
    apply colimit.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact dualInverseFamilyColimitMap_stage sys
      (fun j => (colimit.ι (Native.moduleDiagram sys) j ≫ f).hom) _ i x
  right_inv s := by
    apply Subtype.ext
    funext i
    apply LinearMap.ext
    intro x
    exact dualInverseFamilyColimitMap_stage sys s.val s.property i x

/-- Full algebraic duality equivalence `Hom(colimit Aᵢ, R) ≃ limit Hom(Aᵢ, R)`
between morphisms out of `colimit (Native.moduleDiagram sys)` and elements of
`limit (dualModuleDiagram sys)`. -/
noncomputable def colimitHomEquivDualProjectiveLimit
    (sys : DirectInductiveSystem R I A) :
    (colimit (Native.moduleDiagram sys) ⟶ ModuleCat.of R R) ≃
      ((limit (dualModuleDiagram sys) : ModuleCat R) : Type u) :=
  (colimitHomEquivDualInverseFamily sys).trans
    (projectiveLimitEquivDualInverseFamily sys).symm

/-- Projecting the dual-limit image of a colimit functional `f` to stage `i`
recovers the pullback `(colimit.ι i ≫ f).hom`. -/
@[simp] theorem colimitHomEquivDualProjectiveLimit_stage
    (sys : DirectInductiveSystem R I A)
    (f : colimit (Native.moduleDiagram sys) ⟶ ModuleCat.of R R) (i : I) :
    (limit.π (dualModuleDiagram sys) (Opposite.op i)).hom
        (colimitHomEquivDualProjectiveLimit sys f) =
      (colimit.ι (Native.moduleDiagram sys) i ≫ f).hom := by
  have h := projectiveLimitEquivDualInverseFamily_apply sys
    (colimitHomEquivDualProjectiveLimit sys f) i
  rw [← h]
  simp [colimitHomEquivDualProjectiveLimit, colimitHomEquivDualInverseFamily]
  rfl

end FilteredColimit.DualLimitBridge
