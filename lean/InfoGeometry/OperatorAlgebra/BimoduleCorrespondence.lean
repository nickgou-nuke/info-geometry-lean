/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Module.Bimodule
import Mathlib.RingTheory.Morita.Basic
import Mathlib.RingTheory.Morita.Matrix
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import InfoGeometry.OperatorAlgebra.TracialGNSRightMultiplication
import InfoGeometry.OperatorAlgebra.TracialGNSCommutator
import InfoGeometry.OperatorAlgebra.GNSMathlibBridge
import InfoGeometry.Modular.TomitaCommutantDuality
import InfoGeometry.Modular.ComplexMatrixTomitaDuality
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
import InfoGeometry.Canonical.Cl11MoritaNeutralStabilization
import InfoGeometry.Canonical.StandardFormCore

set_option autoImplicit false

/-!
# Bimodule Correspondences, Connes Fusion, Morita Equivalence, and Standard Form Right Actions

This module implements Milestone M6 (`E3a`, `E3b`) of `docs/R3_ERLANGEN_CORRESPONDENCE_ARCHETYPE_SPEC.md`.
-/

noncomputable section

open scoped ComplexOrder InnerProductSpace TensorProduct MatrixOrder

namespace InfoGeometry.OperatorAlgebra.BimoduleCorrespondence

universe u u₁ u₂ u₃ v w

/-! =========================================================================
    1. Algebraic *-Algebra Correspondences (B → A)
    ========================================================================= -/

/-- An algebraic `A`-`B` correspondence (oriented as an arrow `B → A`):
a `ℂ`-vector space equipped with commuting `ℂ`-linear left `A`-action and right `B`-action. -/
def StarAlgCorrespondence
    (A : Type u₁) (B : Type u₂)
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B] : Type (max u₁ u₂ (v + 1)) :=
  { d : Σ (H : Type v) (_ : AddCommGroup H) (_ : Module ℂ H),
      (A →ₐ[ℂ] Module.End ℂ H) × (Bᵐᵒᵖ →ₐ[ℂ] Module.End ℂ H) //
    ∀ (a : A) (b : B), Commute (d.2.2.2.1 a) (d.2.2.2.2 (MulOpposite.op b)) }

namespace StarAlgCorrespondence

section Accessors

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

@[reducible] def H (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : Type v := C.1.1

@[instance_reducible, instance] def addCommGroup (C : StarAlgCorrespondence.{u₁, u₂, v} A B) :
    AddCommGroup C.H :=
  C.1.2.1

@[instance_reducible, instance] def moduleℂ (C : StarAlgCorrespondence.{u₁, u₂, v} A B) :
    Module ℂ C.H :=
  C.1.2.2.1

@[reducible] def lAction (C : StarAlgCorrespondence.{u₁, u₂, v} A B) :
    A →ₐ[ℂ] Module.End ℂ C.H :=
  C.1.2.2.2.1

@[reducible] def rAction (C : StarAlgCorrespondence.{u₁, u₂, v} A B) :
    Bᵐᵒᵖ →ₐ[ℂ] Module.End ℂ C.H :=
  C.1.2.2.2.2

theorem commute_actions (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a : A) (b : B) :
    Commute (C.lAction a) (C.rAction (MulOpposite.op b)) :=
  C.2 a b

@[reducible] def mk (H : Type v) [AddCommGroup H] [Module ℂ H]
    (lAction : A →ₐ[ℂ] Module.End ℂ H)
    (rAction : Bᵐᵒᵖ →ₐ[ℂ] Module.End ℂ H)
    (commute_actions : ∀ (a : A) (b : B), Commute (lAction a) (rAction (MulOpposite.op b))) :
    StarAlgCorrespondence.{u₁, u₂, v} A B :=
  ⟨⟨H, inferInstance, inferInstance, lAction, rAction⟩, commute_actions⟩

end Accessors

section Actions

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

/-- Type synonym exposing `Module A` and `Module Bᵐᵒᵖ` instances without polluting `H`. -/
def Carrier (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : Type v := C.H

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : AddCommGroup C.Carrier :=
  C.addCommGroup

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : Module ℂ C.Carrier :=
  C.moduleℂ

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : Module A C.Carrier :=
  Module.compHom C.H C.lAction.toRingHom

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : Module Bᵐᵒᵖ C.Carrier :=
  Module.compHom C.H C.rAction.toRingHom

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : IsScalarTower ℂ A C.Carrier where
  smul_assoc c a x := by
    change C.lAction (c • a) x = c • C.lAction a x
    rw [map_smul]
    rfl

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : IsScalarTower ℂ Bᵐᵒᵖ C.Carrier where
  smul_assoc c b x := by
    change C.rAction (c • b) x = c • C.rAction b x
    rw [map_smul]
    rfl

instance (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : SMulCommClass A Bᵐᵒᵖ C.Carrier where
  smul_comm a b x := by
    change C.lAction a (C.rAction b x) = C.rAction b (C.lAction a x)
    rcases b with ⟨b⟩
    exact congrArg (fun f : Module.End ℂ C.H => f x) (C.commute_actions a b).eq

/-- Left action `a • x` of `A` on `C.H`. -/
def lAct (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a : A) (x : C.H) : C.H :=
  C.lAction a x

/-- Right action `x • b` of `B` on `C.H`. -/
def rAct (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) (b : B) : C.H :=
  C.rAction (MulOpposite.op b) x

@[simp] theorem lAct_one (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) :
    C.lAct 1 x = x := by
  simp [lAct]

@[simp] theorem lAct_zero (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) :
    C.lAct 0 x = 0 := by
  simp [lAct]

@[simp] theorem lAct_add (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a₁ a₂ : A) (x : C.H) :
    C.lAct (a₁ + a₂) x = C.lAct a₁ x + C.lAct a₂ x := by
  simp [lAct]

@[simp] theorem lAct_apply_add (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a : A) (x y : C.H) :
    C.lAct a (x + y) = C.lAct a x + C.lAct a y := by
  simp [lAct]

@[simp] theorem lAct_apply_zero (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a : A) :
    C.lAct a 0 = 0 := by
  simp [lAct]

@[simp] theorem lAct_mul (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a₁ a₂ : A) (x : C.H) :
    C.lAct (a₁ * a₂) x = C.lAct a₁ (C.lAct a₂ x) := by
  simp [lAct]

@[simp] theorem lAct_smul (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (c : ℂ) (a : A) (x : C.H) :
    C.lAct (c • a) x = c • C.lAct a x := by
  simp [lAct]

@[simp] theorem lAct_apply_smul (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a : A) (c : ℂ) (x : C.H) :
    C.lAct a (c • x) = c • C.lAct a x := by
  simp [lAct]

@[simp] theorem rAct_one (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) :
    C.rAct x 1 = x := by
  simp [rAct]

@[simp] theorem rAct_zero (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) :
    C.rAct x 0 = 0 := by
  simp [rAct]

@[simp] theorem rAct_add (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) (b₁ b₂ : B) :
    C.rAct x (b₁ + b₂) = C.rAct x b₁ + C.rAct x b₂ := by
  simp [rAct]

@[simp] theorem rAct_apply_add (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x y : C.H) (b : B) :
    C.rAct (x + y) b = C.rAct x b + C.rAct y b := by
  simp [rAct]

@[simp] theorem rAct_apply_zero (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (b : B) :
    C.rAct 0 b = 0 := by
  simp [rAct]

@[simp] theorem rAct_mul (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) (b₁ b₂ : B) :
    C.rAct x (b₁ * b₂) = C.rAct (C.rAct x b₁) b₂ := by
  simp [rAct]

@[simp] theorem rAct_smul (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (x : C.H) (c : ℂ) (b : B) :
    C.rAct x (c • b) = c • C.rAct x b := by
  simp [rAct]

@[simp] theorem rAct_apply_smul (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (c : ℂ) (x : C.H) (b : B) :
    C.rAct (c • x) b = c • C.rAct x b := by
  simp [rAct]

theorem lAct_rAct (C : StarAlgCorrespondence.{u₁, u₂, v} A B) (a : A) (x : C.H) (b : B) :
    C.lAct a (C.rAct x b) = C.rAct (C.lAct a x) b :=
  congrArg (fun f : Module.End ℂ C.H => f x) (C.commute_actions a b).eq

/-- Construct a `StarAlgCorrespondence` from an existing `A`-`Bᵐᵒᵖ`-bimodule. -/
def ofBimodule (H : Type v) [AddCommGroup H] [Module ℂ H]
    [Module A H] [Module Bᵐᵒᵖ H]
    [IsScalarTower ℂ A H] [IsScalarTower ℂ Bᵐᵒᵖ H]
    [SMulCommClass A Bᵐᵒᵖ H] : StarAlgCorrespondence.{u₁, u₂, v} A B :=
  StarAlgCorrespondence.mk H
    { toFun := fun a =>
        { toFun := fun x => a • x
          map_add' := fun x y => smul_add a x y
          map_smul' := fun c x => by
            rw [RingHom.id_apply]
            exact smul_algebra_smul_comm c a x }
      map_one' := by ext x; simp
      map_mul' := fun a₁ a₂ => by ext x; simp [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun a₁ a₂ => by ext x; simp [add_smul]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
    { toFun := fun b =>
        { toFun := fun x => b • x
          map_add' := fun x y => smul_add b x y
          map_smul' := fun c x => by
            rw [RingHom.id_apply]
            exact smul_algebra_smul_comm c b x }
      map_one' := by ext x; simp
      map_mul' := fun b₁ b₂ => by ext x; simp [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun b₁ b₂ => by ext x; simp [add_smul]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
    (fun a b => by
      ext x
      exact smul_comm a (MulOpposite.op b) x)

/-- The identity correspondence `A` as an `A`-`A` bimodule (`A → A`). -/
@[reducible] def identity (A : Type u₁) [Ring A] [Algebra ℂ A] [StarRing A] :
    StarAlgCorrespondence.{u₁, u₁, u₁} A A :=
  StarAlgCorrespondence.mk A
    (Algebra.lmul ℂ A)
    { toFun := fun b =>
        { toFun := fun x => x * b.unop
          map_add' := fun x y => add_mul x y b.unop
          map_smul' := fun c x => by simp }
      map_one' := by ext x; simp
      map_mul' := fun b₁ b₂ => by ext x; simp [mul_assoc]
      map_zero' := by ext x; simp
      map_add' := fun b₁ b₂ => by ext x; simp [mul_add]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
    (fun a b => by
      ext x
      exact (mul_assoc a x b).symm)

@[simp] theorem identity_lAct (A : Type u₁) [Ring A] [Algebra ℂ A] [StarRing A] (a x : A) :
    (identity A).lAct a x = a * x := rfl

@[simp] theorem identity_rAct (A : Type u₁) [Ring A] [Algebra ℂ A] [StarRing A] (x b : A) :
    (identity A).rAct x b = x * b := rfl

end Actions

end StarAlgCorrespondence

/-- A 2-morphism of algebraic `A`-`B` correspondences: `A`-`B`-bilinear `ℂ`-linear map. -/
def StarAlgCorrespondenceHom
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B) : Type v :=
  { f : C₁.H →ₗ[ℂ] C₂.H //
    (∀ (a : A) (x : C₁.H), f (C₁.lAct a x) = C₂.lAct a (f x)) ∧
    (∀ (x : C₁.H) (b : B), f (C₁.rAct x b) = C₂.rAct (f x) b) }

namespace StarAlgCorrespondenceHom

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

@[reducible] def mk {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (toLinearMap : C₁.H →ₗ[ℂ] C₂.H)
    (map_lAct' : ∀ (a : A) (x : C₁.H), toLinearMap (C₁.lAct a x) = C₂.lAct a (toLinearMap x))
    (map_rAct' : ∀ (x : C₁.H) (b : B), toLinearMap (C₁.rAct x b) = C₂.rAct (toLinearMap x) b) :
    StarAlgCorrespondenceHom C₁ C₂ :=
  ⟨toLinearMap, map_lAct', map_rAct'⟩

@[reducible] def toLinearMap {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) : C₁.H →ₗ[ℂ] C₂.H := f.1

theorem map_lAct' {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) (a : A) (x : C₁.H) :
    f.toLinearMap (C₁.lAct a x) = C₂.lAct a (f.toLinearMap x) :=
  f.2.1 a x

theorem map_rAct' {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) (x : C₁.H) (b : B) :
    f.toLinearMap (C₁.rAct x b) = C₂.rAct (f.toLinearMap x) b :=
  f.2.2 x b

instance {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B} :
    FunLike (StarAlgCorrespondenceHom C₁ C₂) C₁.H C₂.H where
  coe f := f.toLinearMap
  coe_injective f g h := by
    rcases f with ⟨f, _, _⟩
    rcases g with ⟨g, _, _⟩
    congr 1
    exact LinearMap.coe_injective h

@[ext]
theorem ext {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {f g : StarAlgCorrespondenceHom C₁ C₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_lAct {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) (a : A) (x : C₁.H) :
    f (C₁.lAct a x) = C₂.lAct a (f x) :=
  f.map_lAct' a x

@[simp] theorem map_rAct {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) (x : C₁.H) (b : B) :
    f (C₁.rAct x b) = C₂.rAct (f x) b :=
  f.map_rAct' x b

@[simp] theorem map_zero {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) : f 0 = 0 :=
  f.toLinearMap.map_zero

@[simp] theorem map_add {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) (x y : C₁.H) :
    f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y

@[simp] theorem map_smul {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (f : StarAlgCorrespondenceHom C₁ C₂) (c : ℂ) (x : C₁.H) :
    f (c • x) = c • f x :=
  f.toLinearMap.map_smul c x

/-- Identity 2-morphism of correspondences. -/
def id (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : StarAlgCorrespondenceHom C C :=
  StarAlgCorrespondenceHom.mk LinearMap.id (fun _ _ => rfl) (fun _ _ => rfl)

/-- Composition of 2-morphisms of correspondences. -/
def comp {C₁ C₂ C₃ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (g : StarAlgCorrespondenceHom C₂ C₃) (f : StarAlgCorrespondenceHom C₁ C₂) :
    StarAlgCorrespondenceHom C₁ C₃ :=
  StarAlgCorrespondenceHom.mk
    (g.toLinearMap.comp f.toLinearMap)
    (fun a x => by
      change g (f (C₁.lAct a x)) = C₃.lAct a (g (f x))
      rw [f.map_lAct, g.map_lAct])
    (fun x b => by
      change g (f (C₁.rAct x b)) = C₃.rAct (g (f x)) b
      rw [f.map_rAct, g.map_rAct])

@[simp] theorem id_apply {C : StarAlgCorrespondence.{u₁, u₂, v} A B} (x : C.H) :
    id C x = x := rfl

@[simp] theorem comp_apply {C₁ C₂ C₃ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (g : StarAlgCorrespondenceHom C₂ C₃) (f : StarAlgCorrespondenceHom C₁ C₂) (x : C₁.H) :
    comp g f x = g (f x) := rfl

end StarAlgCorrespondenceHom

/-- An isomorphism (invertible 2-morphism) of algebraic `A`-`B` correspondences. -/
def StarAlgCorrespondenceEquiv
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B) : Type v :=
  { p : StarAlgCorrespondenceHom C₁ C₂ × StarAlgCorrespondenceHom C₂ C₁ //
    StarAlgCorrespondenceHom.comp p.2 p.1 = StarAlgCorrespondenceHom.id C₁ ∧
    StarAlgCorrespondenceHom.comp p.1 p.2 = StarAlgCorrespondenceHom.id C₂ }

namespace StarAlgCorrespondenceEquiv

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

@[reducible] def mk {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (toHom : StarAlgCorrespondenceHom C₁ C₂)
    (invHom : StarAlgCorrespondenceHom C₂ C₁)
    (left_inv : StarAlgCorrespondenceHom.comp invHom toHom = StarAlgCorrespondenceHom.id C₁)
    (right_inv : StarAlgCorrespondenceHom.comp toHom invHom = StarAlgCorrespondenceHom.id C₂) :
    StarAlgCorrespondenceEquiv C₁ C₂ :=
  ⟨(toHom, invHom), left_inv, right_inv⟩

@[reducible] def toHom {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) : StarAlgCorrespondenceHom C₁ C₂ := e.1.1

@[reducible] def invHom {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) : StarAlgCorrespondenceHom C₂ C₁ := e.1.2

theorem left_inv {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) :
    StarAlgCorrespondenceHom.comp e.invHom e.toHom = StarAlgCorrespondenceHom.id C₁ :=
  e.2.1

theorem right_inv {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) :
    StarAlgCorrespondenceHom.comp e.toHom e.invHom = StarAlgCorrespondenceHom.id C₂ :=
  e.2.2

instance {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B} :
    EquivLike (StarAlgCorrespondenceEquiv C₁ C₂) C₁.H C₂.H where
  coe e := e.toHom
  inv e := e.invHom
  left_inv e x := by
    have h := congrArg (fun f : StarAlgCorrespondenceHom C₁ C₁ => f x) e.left_inv
    simpa using h
  right_inv e y := by
    have h := congrArg (fun f : StarAlgCorrespondenceHom C₂ C₂ => f y) e.right_inv
    simpa using h
  coe_injective' e₁ e₂ h₁ h₂ := by
    rcases e₁ with ⟨⟨f₁, g₁⟩, _, _⟩
    rcases e₂ with ⟨⟨f₂, g₂⟩, _, _⟩
    have hf : f₁ = f₂ := StarAlgCorrespondenceHom.ext fun x => congrFun h₁ x
    have hg : g₁ = g₂ := StarAlgCorrespondenceHom.ext fun y => congrFun h₂ y
    subst hf; subst hg; rfl

/-- Reflexivity of correspondence isomorphism. -/
def refl (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : StarAlgCorrespondenceEquiv C C :=
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.id C)
    (StarAlgCorrespondenceHom.id C)
    (by ext x; rfl)
    (by ext x; rfl)

/-- Symmetry of correspondence isomorphism. -/
def symm {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) : StarAlgCorrespondenceEquiv C₂ C₁ :=
  StarAlgCorrespondenceEquiv.mk e.invHom e.toHom e.right_inv e.left_inv

/-- Transitivity of correspondence isomorphism. -/
def trans {C₁ C₂ C₃ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e₁ : StarAlgCorrespondenceEquiv C₁ C₂) (e₂ : StarAlgCorrespondenceEquiv C₂ C₃) :
    StarAlgCorrespondenceEquiv C₁ C₃ :=
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.comp e₂.toHom e₁.toHom)
    (StarAlgCorrespondenceHom.comp e₁.invHom e₂.invHom)
    (by
      ext x
      have h2 := congrArg (fun f : StarAlgCorrespondenceHom C₂ C₂ => f (e₁.toHom x)) e₂.left_inv
      have h1 := congrArg (fun f : StarAlgCorrespondenceHom C₁ C₁ => f x) e₁.left_inv
      simp only [StarAlgCorrespondenceHom.comp_apply, StarAlgCorrespondenceHom.id_apply] at h2 h1 ⊢
      rw [h2, h1])
    (by
      ext z
      have h1 := congrArg (fun f : StarAlgCorrespondenceHom C₂ C₂ => f (e₂.invHom z)) e₁.right_inv
      have h2 := congrArg (fun f : StarAlgCorrespondenceHom C₃ C₃ => f z) e₂.right_inv
      simp only [StarAlgCorrespondenceHom.comp_apply, StarAlgCorrespondenceHom.id_apply] at h1 h2 ⊢
      rw [h1, h2])

@[simp] theorem apply_symm_apply {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) (y : C₂.H) :
    e.toHom (e.invHom y) = y := by
  have h := congrArg (fun f : StarAlgCorrespondenceHom C₂ C₂ => f y) e.right_inv
  simpa using h

@[simp] theorem symm_apply_apply {C₁ C₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (e : StarAlgCorrespondenceEquiv C₁ C₂) (x : C₁.H) :
    e.invHom (e.toHom x) = x := by
  have h := congrArg (fun f : StarAlgCorrespondenceHom C₁ C₁ => f x) e.left_inv
  simpa using h

end StarAlgCorrespondenceEquiv

/-! =========================================================================
    2. Hilbert & Von Neumann Correspondences (E3a + E3b Unified Structure)
    ========================================================================= -/

private def HilbertCarrier : Type (v + 1) :=
  Σ' (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H), CompleteSpace H

private def HilbertCarrier.H (S : HilbertCarrier.{v}) : Type v := S.1

@[instance_reducible, instance] private def HilbertCarrier.normedGroup (S : HilbertCarrier.{v}) :
    NormedAddCommGroup S.H := S.2.1

@[instance_reducible, instance] private def HilbertCarrier.innerSpace (S : HilbertCarrier.{v}) :
    InnerProductSpace ℂ S.H := S.2.2.1

private theorem HilbertCarrier.complete (S : HilbertCarrier.{v}) :
    CompleteSpace S.H := S.2.2.2

attribute [instance] HilbertCarrier.complete

/-- A Hilbert `A`-`B` correspondence (arrow `B → A`):
a Hilbert space `H` with commuting unital `*`-homomorphism `leftRep : A →⋆ₐ[ℂ] B(H)`
and `rightRep : Bᵐᵒᵖ →⋆ₐ[ℂ] B(H)`. -/
def HilbertCorrespondence
    (A : Type u₁) (B : Type u₂)
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B] : Type (max u₁ u₂ (v + 1)) :=
  Σ (S : HilbertCarrier.{v}),
    { p : (A →⋆ₐ[ℂ] (S.H →L[ℂ] S.H)) × (Bᵐᵒᵖ →⋆ₐ[ℂ] (S.H →L[ℂ] S.H)) //
      ∀ (a : A) (b : B), Commute (p.1 a) (p.2 (MulOpposite.op b)) }

namespace HilbertCorrespondence

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

def mk (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (leftRep : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (rightRep : Bᵐᵒᵖ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (left_right_comm : ∀ (a : A) (b : B), Commute (leftRep a) (rightRep (MulOpposite.op b))) :
    HilbertCorrespondence.{u₁, u₂, v} A B :=
  ⟨⟨H, inferInstance, inferInstance, inferInstance⟩, ⟨⟨leftRep, rightRep⟩, left_right_comm⟩⟩

@[reducible] def H (C : HilbertCorrespondence.{u₁, u₂, v} A B) : Type v := C.1.H

@[reducible] def normedGroup (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    NormedAddCommGroup C.H :=
  C.1.normedGroup

@[reducible] def innerSpace (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    InnerProductSpace ℂ C.H :=
  C.1.innerSpace

theorem complete (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    CompleteSpace C.H :=
  C.1.complete

def leftRep (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    A →⋆ₐ[ℂ] (C.H →L[ℂ] C.H) :=
  C.2.1.1

def rightRep (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    Bᵐᵒᵖ →⋆ₐ[ℂ] (C.H →L[ℂ] C.H) :=
  C.2.1.2

theorem left_right_comm (C : HilbertCorrespondence.{u₁, u₂, v} A B) (a : A) (b : B) :
    Commute (C.leftRep a) (C.rightRep (MulOpposite.op b)) :=
  C.2.2 a b

/-- Forget the Hilbert topology and view a `HilbertCorrespondence` as an algebraic
`StarAlgCorrespondence`. -/
def toStarAlgCorrespondence (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    StarAlgCorrespondence.{u₁, u₂, v} A B :=
  StarAlgCorrespondence.mk C.H
    { toFun := fun a => (C.leftRep a).toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun a₁ a₂ => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun a₁ a₂ => by ext x; simp
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
    { toFun := fun b => (C.rightRep b).toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun b₁ b₂ => by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun b₁ b₂ => by ext x; simp
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one] }
    (fun a b => by
      ext x
      exact congrArg (fun T : C.H →L[ℂ] C.H => T x) (C.left_right_comm a b).eq)

/-- Left `A`-action `a · x := C.leftRep a x`. -/
def lAct (C : HilbertCorrespondence.{u₁, u₂, v} A B) (a : A) (x : C.H) : C.H :=
  C.leftRep a x

/-- Right `B`-action `x · b := C.rightRep (MulOpposite.op b) x`. -/
def rAct (C : HilbertCorrespondence.{u₁, u₂, v} A B) (x : C.H) (b : B) : C.H :=
  C.rightRep (MulOpposite.op b) x

@[simp] theorem lAct_def (C : HilbertCorrespondence.{u₁, u₂, v} A B) (a : A) (x : C.H) :
    C.lAct a x = C.leftRep a x := rfl

@[simp] theorem rAct_def (C : HilbertCorrespondence.{u₁, u₂, v} A B) (x : C.H) (b : B) :
    C.rAct x b = C.rightRep (MulOpposite.op b) x := rfl

/-- Type synonym exposing `Module A` and `Module Bᵐᵒᵖ` instances on a `HilbertCorrespondence`. -/
def Carrier (C : HilbertCorrespondence.{u₁, u₂, v} A B) : Type v := C.H

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : NormedAddCommGroup C.Carrier :=
  C.normedGroup

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : InnerProductSpace ℂ C.Carrier :=
  C.innerSpace

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : CompleteSpace C.Carrier :=
  C.complete

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : Module A C.Carrier :=
  Module.compHom C.H C.leftRep.toRingHom

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : Module Bᵐᵒᵖ C.Carrier :=
  Module.compHom C.H C.rightRep.toRingHom

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : IsScalarTower ℂ A C.Carrier where
  smul_assoc c a x := by
    change C.leftRep (c • a) x = c • C.leftRep a x
    rw [map_smul]
    rfl

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : IsScalarTower ℂ Bᵐᵒᵖ C.Carrier where
  smul_assoc c b x := by
    change C.rightRep (c • b) x = c • C.rightRep b x
    rw [map_smul]
    rfl

instance (C : HilbertCorrespondence.{u₁, u₂, v} A B) : SMulCommClass A Bᵐᵒᵖ C.Carrier where
  smul_comm a b x := by
    change C.leftRep a (C.rightRep b x) = C.rightRep b (C.leftRep a x)
    rcases b with ⟨b⟩
    exact congrArg (fun T : C.H →L[ℂ] C.H => T x) (C.left_right_comm a b).eq

/-- Construct a `HilbertCorrespondence` from an `A`-`Bᵐᵒᵖ`-bimodule on a Hilbert space
with continuous, star-adjoint left and right scalar actions. -/
def ofBimodule (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Module A H] [Module Bᵐᵒᵖ H] [IsScalarTower ℂ A H] [IsScalarTower ℂ Bᵐᵒᵖ H]
    [SMulCommClass A Bᵐᵒᵖ H]
    (hLeftCont : ∀ a : A, Continuous (fun x : H => a • x))
    (hLeftStar : ∀ (a : A) (x y : H), ⟪a • x, y⟫_ℂ = ⟪x, (star a) • y⟫_ℂ)
    (hRightCont : ∀ b : Bᵐᵒᵖ, Continuous (fun x : H => b • x))
    (hRightStar : ∀ (b : Bᵐᵒᵖ) (x y : H), ⟪b • x, y⟫_ℂ = ⟪x, (star b) • y⟫_ℂ) :
    HilbertCorrespondence.{u₁, u₂, v} A B :=
  HilbertCorrespondence.mk H
    { toFun := fun a =>
        { toFun := fun x => a • x
          map_add' := fun x y => smul_add a x y
          map_smul' := fun c x => by
            rw [RingHom.id_apply]
            exact smul_algebra_smul_comm c a x
          cont := hLeftCont a }
      map_one' := by ext x; simp
      map_mul' := fun a₁ a₂ => by ext x; simp [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun a₁ a₂ => by ext x; simp [add_smul]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun a => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        intro x y
        dsimp
        simpa only [star_star] using hLeftStar (star a) x y }
    { toFun := fun b =>
        { toFun := fun x => b • x
          map_add' := fun x y => smul_add b x y
          map_smul' := fun c x => by
            rw [RingHom.id_apply]
            exact smul_algebra_smul_comm c b x
          cont := hRightCont b }
      map_one' := by ext x; simp
      map_mul' := fun b₁ b₂ => by ext x; simp [mul_smul]
      map_zero' := by ext x; simp
      map_add' := fun b₁ b₂ => by ext x; simp [add_smul]
      commutes' := fun c => by ext x; simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun b => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
        intro x y
        dsimp
        simpa only [star_star] using hRightStar (star b) x y }
    (fun a b => by
      ext x
      exact smul_comm a (MulOpposite.op b) x)

end HilbertCorrespondence

/-- Bounded `A`-`B`-bilinear intertwiner between Hilbert correspondences. -/
def HilbertCorrespondenceHom
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (C₁ : HilbertCorrespondence.{u₁, u₂, v} A B)
    (C₂ : HilbertCorrespondence.{u₁, u₂, w} A B) : Type (max v w) :=
  { f : C₁.H →L[ℂ] C₂.H //
    (∀ (a : A) (x : C₁.H), f (C₁.leftRep a x) = C₂.leftRep a (f x)) ∧
    (∀ (b : Bᵐᵒᵖ) (x : C₁.H), f (C₁.rightRep b x) = C₂.rightRep b (f x)) }

namespace HilbertCorrespondenceHom

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

@[reducible] def mk {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (toCLM : C₁.H →L[ℂ] C₂.H)
    (map_leftRep' : ∀ (a : A) (x : C₁.H), toCLM (C₁.leftRep a x) = C₂.leftRep a (toCLM x))
    (map_rightRep' : ∀ (b : Bᵐᵒᵖ) (x : C₁.H), toCLM (C₁.rightRep b x) = C₂.rightRep b (toCLM x)) :
    HilbertCorrespondenceHom C₁ C₂ :=
  ⟨toCLM, map_leftRep', map_rightRep'⟩

@[reducible] def toCLM {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (f : HilbertCorrespondenceHom C₁ C₂) : C₁.H →L[ℂ] C₂.H := f.1

theorem map_leftRep' {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (f : HilbertCorrespondenceHom C₁ C₂) (a : A) (x : C₁.H) :
    f.toCLM (C₁.leftRep a x) = C₂.leftRep a (f.toCLM x) :=
  f.2.1 a x

theorem map_rightRep' {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (f : HilbertCorrespondenceHom C₁ C₂) (b : Bᵐᵒᵖ) (x : C₁.H) :
    f.toCLM (C₁.rightRep b x) = C₂.rightRep b (f.toCLM x) :=
  f.2.2 b x

instance {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B} :
    FunLike (HilbertCorrespondenceHom C₁ C₂) C₁.H C₂.H where
  coe f := f.toCLM
  coe_injective f g h := by
    rcases f with ⟨f, _, _⟩
    rcases g with ⟨g, _, _⟩
    congr 1
    exact ContinuousLinearMap.coe_injective (by simpa [toCLM] using h)

@[ext]
theorem ext {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    {f g : HilbertCorrespondenceHom C₁ C₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Convert a bounded Hilbert intertwiner to an algebraic correspondence morphism. -/
def toStarAlgHom {C₁ C₂ : HilbertCorrespondence.{u₁, u₂, v} A B}
    (f : HilbertCorrespondenceHom C₁ C₂) :
    StarAlgCorrespondenceHom C₁.toStarAlgCorrespondence C₂.toStarAlgCorrespondence :=
  StarAlgCorrespondenceHom.mk
    f.toCLM.toLinearMap
    (fun a (x : C₁.H) => f.map_leftRep' a x)
    (fun (x : C₁.H) b => f.map_rightRep' (MulOpposite.op b) x)

end HilbertCorrespondenceHom

/-- Unitary equivalence of Hilbert `A`-`B` correspondences. -/
def HilbertCorrespondenceUnitary
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (C₁ : HilbertCorrespondence.{u₁, u₂, v} A B)
    (C₂ : HilbertCorrespondence.{u₁, u₂, w} A B) : Type (max v w) :=
  { e : C₁.H ≃ₗᵢ[ℂ] C₂.H //
    (∀ (a : A) (x : C₁.H), e (C₁.leftRep a x) = C₂.leftRep a (e x)) ∧
    (∀ (b : Bᵐᵒᵖ) (x : C₁.H), e (C₁.rightRep b x) = C₂.rightRep b (e x)) }

namespace HilbertCorrespondenceUnitary

variable {A : Type u₁} {B : Type u₂}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]

@[reducible] def mk {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (toLIE : C₁.H ≃ₗᵢ[ℂ] C₂.H)
    (map_leftRep' : ∀ (a : A) (x : C₁.H), toLIE (C₁.leftRep a x) = C₂.leftRep a (toLIE x))
    (map_rightRep' : ∀ (b : Bᵐᵒᵖ) (x : C₁.H), toLIE (C₁.rightRep b x) = C₂.rightRep b (toLIE x)) :
    HilbertCorrespondenceUnitary C₁ C₂ :=
  ⟨toLIE, map_leftRep', map_rightRep'⟩

@[reducible] def toLIE {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (e : HilbertCorrespondenceUnitary C₁ C₂) : C₁.H ≃ₗᵢ[ℂ] C₂.H := e.1

theorem map_leftRep' {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (e : HilbertCorrespondenceUnitary C₁ C₂) (a : A) (x : C₁.H) :
    e.toLIE (C₁.leftRep a x) = C₂.leftRep a (e.toLIE x) :=
  e.2.1 a x

theorem map_rightRep' {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (e : HilbertCorrespondenceUnitary C₁ C₂) (b : Bᵐᵒᵖ) (x : C₁.H) :
    e.toLIE (C₁.rightRep b x) = C₂.rightRep b (e.toLIE x) :=
  e.2.2 b x

instance {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B} :
    FunLike (HilbertCorrespondenceUnitary C₁ C₂) C₁.H C₂.H where
  coe e := e.toLIE
  coe_injective e₁ e₂ h := by
    rcases e₁ with ⟨e₁, _, _⟩
    rcases e₂ with ⟨e₂, _, _⟩
    congr 1
    exact LinearIsometryEquiv.coe_injective h

/-- Extract the underlying bounded correspondence intertwiner. -/
def toHom {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (e : HilbertCorrespondenceUnitary C₁ C₂) : HilbertCorrespondenceHom C₁ C₂ :=
  HilbertCorrespondenceHom.mk
    e.toLIE.toContinuousLinearEquiv.toContinuousLinearMap
    e.map_leftRep'
    e.map_rightRep'

/-- Reflexivity of unitary correspondence equivalence. -/
def refl (C : HilbertCorrespondence.{u₁, u₂, v} A B) : HilbertCorrespondenceUnitary C C :=
  HilbertCorrespondenceUnitary.mk
    (LinearIsometryEquiv.refl ℂ C.H)
    (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- Symmetry of unitary correspondence equivalence. -/
def symm {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    (e : HilbertCorrespondenceUnitary C₁ C₂) : HilbertCorrespondenceUnitary C₂ C₁ :=
  HilbertCorrespondenceUnitary.mk
    e.toLIE.symm
    (fun a y => by
      apply e.toLIE.injective
      rw [e.toLIE.apply_symm_apply, e.map_leftRep', e.toLIE.apply_symm_apply])
    (fun b y => by
      apply e.toLIE.injective
      rw [e.toLIE.apply_symm_apply, e.map_rightRep', e.toLIE.apply_symm_apply])

/-- Transitivity of unitary correspondence equivalence. -/
def trans {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₁, u₂, w} A B}
    {C₃ : HilbertCorrespondence.{u₁, u₂, u₃} A B}
    (e₁ : HilbertCorrespondenceUnitary C₁ C₂) (e₂ : HilbertCorrespondenceUnitary C₂ C₃) :
    HilbertCorrespondenceUnitary C₁ C₃ :=
  HilbertCorrespondenceUnitary.mk
    (e₁.toLIE.trans e₂.toLIE)
    (fun a x => by
      change e₂.toLIE (e₁.toLIE (C₁.leftRep a x)) = C₃.leftRep a (e₂.toLIE (e₁.toLIE x))
      rw [e₁.map_leftRep', e₂.map_leftRep'])
    (fun b x => by
      change e₂.toLIE (e₁.toLIE (C₁.rightRep b x)) = C₃.rightRep b (e₂.toLIE (e₁.toLIE x))
      rw [e₁.map_rightRep', e₂.map_rightRep'])

end HilbertCorrespondenceUnitary

/-- Normal (WOT-continuous on bounded balls) operator family on a `VonNeumannAlgebra`.
On norm-bounded subsets of a von Neumann algebra, weak operator continuity captures
the ultraweak/normal continuity condition for `M`-`N` correspondences. -/
def IsNormalVNaMap
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H_M)
    (π : M.toStarSubalgebra → (H →L[ℂ] H)) : Prop :=
  letI : TopologicalSpace M.toStarSubalgebra :=
    TopologicalSpace.induced
      (fun a : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (a : H_M →L[ℂ] H_M))
      inferInstance
  ∀ (R : ℝ) (x y : H),
    ContinuousOn (fun a : M.toStarSubalgebra => ⟪x, π a y⟫_ℂ)
      { a : M.toStarSubalgebra | ‖(a : H_M →L[ℂ] H_M)‖ ≤ R }

/-- A von Neumann `M`-`N` correspondence (arrow `N → M`), extending `HilbertCorrespondence`
with normal (bounded-WOT-continuous) left `M`- and right `N`-actions. -/
def VNaCorrespondence
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    (M : VonNeumannAlgebra H_M) (N : VonNeumannAlgebra H_N) : Type (max u₁ u₂ (v + 1)) :=
  { C : HilbertCorrespondence.{u₁, u₂, v} M.toStarSubalgebra N.toStarSubalgebra //
    IsNormalVNaMap M C.leftRep ∧
    IsNormalVNaMap N (fun b => C.rightRep (MulOpposite.op b)) }

namespace VNaCorrespondence

def mk
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (toHilbertCorrespondence :
      HilbertCorrespondence.{u₁, u₂, v} M.toStarSubalgebra N.toStarSubalgebra)
    (left_normal : IsNormalVNaMap M toHilbertCorrespondence.leftRep)
    (right_normal : IsNormalVNaMap N (fun b => toHilbertCorrespondence.rightRep (MulOpposite.op b))) :
    VNaCorrespondence.{u₁, u₂, v} M N :=
  ⟨toHilbertCorrespondence, left_normal, right_normal⟩

def toHilbertCorrespondence
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (V : VNaCorrespondence.{u₁, u₂, v} M N) :
    HilbertCorrespondence.{u₁, u₂, v} M.toStarSubalgebra N.toStarSubalgebra :=
  V.1

theorem left_normal
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (V : VNaCorrespondence.{u₁, u₂, v} M N) :
    IsNormalVNaMap M V.toHilbertCorrespondence.leftRep :=
  V.2.1

theorem right_normal
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (V : VNaCorrespondence.{u₁, u₂, v} M N) :
    IsNormalVNaMap N (fun b => V.toHilbertCorrespondence.rightRep (MulOpposite.op b)) :=
  V.2.2

@[reducible] def H
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (V : VNaCorrespondence.{u₁, u₂, v} M N) : Type v :=
  V.toHilbertCorrespondence.H

def leftRep
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (V : VNaCorrespondence.{u₁, u₂, v} M N) :
    M.toStarSubalgebra →⋆ₐ[ℂ] (V.H →L[ℂ] V.H) :=
  V.toHilbertCorrespondence.leftRep

def rightRep
    {H_M : Type u₁} [NormedAddCommGroup H_M] [InnerProductSpace ℂ H_M] [CompleteSpace H_M]
    {H_N : Type u₂} [NormedAddCommGroup H_N] [InnerProductSpace ℂ H_N] [CompleteSpace H_N]
    {M : VonNeumannAlgebra H_M} {N : VonNeumannAlgebra H_N}
    (V : VNaCorrespondence.{u₁, u₂, v} M N) :
    N.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] (V.H →L[ℂ] V.H) :=
  V.toHilbertCorrespondence.rightRep

end VNaCorrespondence

/-! =========================================================================
    3. Algebraic Relative Tensor Product & Bicategory (StarAlgObj)
    ========================================================================= -/

section RelativeTensor

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]
  [Ring C] [Algebra ℂ C] [StarRing C]

/-- The `B`-balancing submodule generated by `(x · b) ⊗ y - x ⊗ (b · y)` in `C₁.H ⊗[ℂ] C₂.H`. -/
def relTensorSubmodule
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) :
    Submodule ℂ (C₁.H ⊗[ℂ] C₂.H) :=
  Submodule.span ℂ
    { z | ∃ (x : C₁.H) (b : B) (y : C₂.H),
      z = C₁.rAct x b ⊗ₜ[ℂ] y - x ⊗ₜ[ℂ] C₂.lAct b y }

/-- The algebraic relative tensor product `C₁.H ⊗_B C₂.H`. -/
@[reducible] def RelativeTensorAlgebraic
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) : Type (max v w) :=
  (C₁.H ⊗[ℂ] C₂.H) ⧸ relTensorSubmodule C₁ C₂

/-- Canonical bilinear pure-tensor constructor `x ⊗_B y` in `RelativeTensorAlgebraic C₁ C₂`. -/
def rtmul
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) :
    C₁.H →ₗ[ℂ] C₂.H →ₗ[ℂ] RelativeTensorAlgebraic C₁ C₂ :=
  LinearMap.compr₂ (TensorProduct.mk ℂ C₁.H C₂.H) (relTensorSubmodule C₁ C₂).mkQ

theorem rtmul_apply
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (x : C₁.H) (y : C₂.H) :
    rtmul C₁ C₂ x y = (Submodule.Quotient.mk (x ⊗ₜ[ℂ] y) :
      (C₁.H ⊗[ℂ] C₂.H) ⧸ relTensorSubmodule C₁ C₂) :=
  rfl

@[simp] theorem rtmul_zero_left
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) (y : C₂.H) :
    rtmul C₁ C₂ 0 y = 0 :=
  (rtmul C₁ C₂).map_zero₂ y

@[simp] theorem rtmul_zero_right
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) (x : C₁.H) :
    rtmul C₁ C₂ x 0 = 0 :=
  (rtmul C₁ C₂ x).map_zero

@[simp] theorem rtmul_add_left
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) (x₁ x₂ : C₁.H) (y : C₂.H) :
    rtmul C₁ C₂ (x₁ + x₂) y = rtmul C₁ C₂ x₁ y + rtmul C₁ C₂ x₂ y :=
  (rtmul C₁ C₂).map_add₂ x₁ x₂ y

@[simp] theorem rtmul_add_right
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) (x : C₁.H) (y₁ y₂ : C₂.H) :
    rtmul C₁ C₂ x (y₁ + y₂) = rtmul C₁ C₂ x y₁ + rtmul C₁ C₂ x y₂ :=
  (rtmul C₁ C₂ x).map_add y₁ y₂

@[simp] theorem rtmul_smul_left
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) (c : ℂ) (x : C₁.H) (y : C₂.H) :
    rtmul C₁ C₂ (c • x) y = c • rtmul C₁ C₂ x y :=
  (rtmul C₁ C₂).map_smul₂ c x y

@[simp] theorem rtmul_smul_right
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) (c : ℂ) (x : C₁.H) (y : C₂.H) :
    rtmul C₁ C₂ x (c • y) = c • rtmul C₁ C₂ x y :=
  (rtmul C₁ C₂ x).map_smul c y

/-- Balancing law `(x · b) ⊗_B y = x ⊗_B (b · y)` in `RelativeTensorAlgebraic`. -/
theorem rtmul_balanced
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (x : C₁.H) (b : B) (y : C₂.H) :
    rtmul C₁ C₂ (C₁.rAct x b) y = rtmul C₁ C₂ x (C₂.lAct b y) := by
  change (Submodule.Quotient.mk (C₁.rAct x b ⊗ₜ[ℂ] y) :
      (C₁.H ⊗[ℂ] C₂.H) ⧸ relTensorSubmodule C₁ C₂) =
    Submodule.Quotient.mk (x ⊗ₜ[ℂ] C₂.lAct b y)
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨x, b, y, rfl⟩

namespace RelativeTensor

/-- Universal property of `RelativeTensorAlgebraic`: any `B`-balanced `ℂ`-bilinear map
factors uniquely through `RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ] M`. -/
def lift
    {C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : C₁.H →ₗ[ℂ] C₂.H →ₗ[ℂ] M)
    (hbal : ∀ (x : C₁.H) (b : B) (y : C₂.H), f (C₁.rAct x b) y = f x (C₂.lAct b y)) :
    RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ] M :=
  (relTensorSubmodule C₁ C₂).liftQ (TensorProduct.lift f) <| by
    intro z hz
    rw [LinearMap.mem_ker]
    refine Submodule.span_induction ?_ (map_zero _)
      (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
      (fun c u _ hu => by rw [map_smul, hu, smul_zero]) hz
    rintro _ ⟨x, b, y, rfl⟩
    simp [map_sub, hbal x b y]

@[simp]
theorem lift_rtmul
    {C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : C₁.H →ₗ[ℂ] C₂.H →ₗ[ℂ] M)
    (hbal : ∀ (x : C₁.H) (b : B) (y : C₂.H), f (C₁.rAct x b) y = f x (C₂.lAct b y))
    (x : C₁.H) (y : C₂.H) :
    lift f hbal (rtmul C₁ C₂ x y) = f x y := by
  change (relTensorSubmodule C₁ C₂).liftQ (TensorProduct.lift f) _
      ((relTensorSubmodule C₁ C₂).mkQ (x ⊗ₜ[ℂ] y)) = f x y
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
  simp

/-- Induction principle on `RelativeTensorAlgebraic` reducing to `rtmul x y` and `+`. -/
@[elab_as_elim]
theorem inductionOn
    {C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C}
    {motive : RelativeTensorAlgebraic C₁ C₂ → Prop}
    (q : RelativeTensorAlgebraic C₁ C₂)
    (rtmul : ∀ (x : C₁.H) (y : C₂.H), motive (rtmul C₁ C₂ x y))
    (add : ∀ {p q : RelativeTensorAlgebraic C₁ C₂}, motive p → motive q → motive (p + q)) :
    motive q := by
  induction q using Submodule.Quotient.induction_on with | _ z =>
  exact TensorProduct.inductionOn z rtmul (fun _ _ hu hv => add hu hv)

/-- Extensionality on `RelativeTensorAlgebraic`: two `ℂ`-linear maps agreeing on `rtmul`
are equal. -/
@[ext]
theorem ext
    {C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    {g₁ g₂ : RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ] M}
    (h : ∀ (x : C₁.H) (y : C₂.H), g₁ (rtmul C₁ C₂ x y) = g₂ (rtmul C₁ C₂ x y)) :
    g₁ = g₂ := by
  apply LinearMap.ext
  intro q
  induction q using RelativeTensor.inductionOn with
  | rtmul x y => exact h x y
  | add hu hv => simp [map_add, hu, hv]

end RelativeTensor

/-- Left `A`-action on `RelativeTensorAlgebraic C₁ C₂`. -/
def relTensorLeftMap
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (a : A) :
    RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ] RelativeTensorAlgebraic C₁ C₂ :=
  RelativeTensor.lift
    { toFun := fun x =>
        { toFun := fun y => rtmul C₁ C₂ (C₁.lAct a x) y
          map_add' := fun y₁ y₂ => by simp [map_add]
          map_smul' := fun c y => by simp }
      map_add' := fun x₁ x₂ => by ext y; simp [map_add]
      map_smul' := fun c x => by ext y; simp }
    (fun x b y => by
      dsimp
      rw [C₁.lAct_rAct a x b, rtmul_balanced])

@[simp]
theorem relTensorLeftMap_rtmul
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (a : A) (x : C₁.H) (y : C₂.H) :
    relTensorLeftMap C₁ C₂ a (rtmul C₁ C₂ x y) = rtmul C₁ C₂ (C₁.lAct a x) y :=
  RelativeTensor.lift_rtmul _ _ x y

/-- Right `C`-action on `RelativeTensorAlgebraic C₁ C₂`. -/
def relTensorRightMap
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (c : C) :
    RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ] RelativeTensorAlgebraic C₁ C₂ :=
  RelativeTensor.lift
    { toFun := fun x =>
        { toFun := fun y => rtmul C₁ C₂ x (C₂.rAct y c)
          map_add' := fun y₁ y₂ => by simp [map_add]
          map_smul' := fun s y => by simp }
      map_add' := fun x₁ x₂ => by ext y; simp [map_add]
      map_smul' := fun s x => by ext y; simp }
    (fun x b y => by
      dsimp
      rw [rtmul_balanced, C₂.lAct_rAct])

@[simp]
theorem relTensorRightMap_rtmul
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (c : C) (x : C₁.H) (y : C₂.H) :
    relTensorRightMap C₁ C₂ c (rtmul C₁ C₂ x y) = rtmul C₁ C₂ x (C₂.rAct y c) :=
  RelativeTensor.lift_rtmul _ _ x y

/-- Composition of correspondences `C₁ ⊗_B C₂` as an `A`-`C` correspondence. -/
@[reducible] def relTensor
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C) :
    StarAlgCorrespondence.{u₁, u₃, max v w} A C :=
  StarAlgCorrespondence.mk (RelativeTensorAlgebraic C₁ C₂)
    { toFun := relTensorLeftMap C₁ C₂
      map_one' := by
        apply RelativeTensor.ext; intro x y; simp
      map_mul' := fun a₁ a₂ => by
        apply RelativeTensor.ext; intro x y; simp
      map_zero' := by
        apply RelativeTensor.ext; intro x y
        change relTensorLeftMap C₁ C₂ 0 (rtmul C₁ C₂ x y) = 0
        simp [map_zero]
      map_add' := fun a₁ a₂ => by
        apply RelativeTensor.ext; intro x y
        change relTensorLeftMap C₁ C₂ (a₁ + a₂) (rtmul C₁ C₂ x y) =
          relTensorLeftMap C₁ C₂ a₁ (rtmul C₁ C₂ x y) +
            relTensorLeftMap C₁ C₂ a₂ (rtmul C₁ C₂ x y)
        simp [map_add]
      commutes' := fun s => by
        apply RelativeTensor.ext; intro x y
        change relTensorLeftMap C₁ C₂ (algebraMap ℂ A s) (rtmul C₁ C₂ x y) =
          s • rtmul C₁ C₂ x y
        rw [Algebra.algebraMap_eq_smul_one]
        simp }
    { toFun := fun c => relTensorRightMap C₁ C₂ c.unop
      map_one' := by
        apply RelativeTensor.ext; intro x y; simp
      map_mul' := fun c₁ c₂ => by
        apply RelativeTensor.ext; intro x y; simp
      map_zero' := by
        apply RelativeTensor.ext; intro x y
        change relTensorRightMap C₁ C₂ 0 (rtmul C₁ C₂ x y) = 0
        simp [map_zero]
      map_add' := fun c₁ c₂ => by
        apply RelativeTensor.ext; intro x y
        change relTensorRightMap C₁ C₂ (c₁.unop + c₂.unop) (rtmul C₁ C₂ x y) =
          relTensorRightMap C₁ C₂ c₁.unop (rtmul C₁ C₂ x y) +
            relTensorRightMap C₁ C₂ c₂.unop (rtmul C₁ C₂ x y)
        simp [map_add]
      commutes' := fun s => by
        apply RelativeTensor.ext; intro x y
        change relTensorRightMap C₁ C₂ (algebraMap ℂ C s) (rtmul C₁ C₂ x y) =
          s • rtmul C₁ C₂ x y
        rw [Algebra.algebraMap_eq_smul_one]
        simp }
    (fun a c => by
      apply RelativeTensor.ext; intro x y
      simp)

@[simp]
theorem relTensor_lAct_rtmul
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (a : A) (x : C₁.H) (y : C₂.H) :
    (relTensor C₁ C₂).lAct a (rtmul C₁ C₂ x y) = rtmul C₁ C₂ (C₁.lAct a x) y :=
  relTensorLeftMap_rtmul C₁ C₂ a x y

@[simp]
theorem relTensor_rAct_rtmul
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, w} B C)
    (x : C₁.H) (y : C₂.H) (c : C) :
    (relTensor C₁ C₂).rAct (rtmul C₁ C₂ x y) c = rtmul C₁ C₂ x (C₂.rAct y c) :=
  relTensorRightMap_rtmul C₁ C₂ c x y

private def relTensorMapLM
    {C₁ C₁' : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ C₂' : StarAlgCorrespondence.{u₂, u₃, w} B C}
    (f : StarAlgCorrespondenceHom C₁ C₁')
    (g : StarAlgCorrespondenceHom C₂ C₂') :
    RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ] RelativeTensorAlgebraic C₁' C₂' :=
  RelativeTensor.lift
    { toFun := fun x => (rtmul C₁' C₂' (f x)).comp g.toLinearMap
      map_add' := fun x₁ x₂ => by
        ext y; simp [StarAlgCorrespondenceHom.map_add]
      map_smul' := fun s x => by
        ext y; simp [StarAlgCorrespondenceHom.map_smul] }
    (fun x b y => by
      dsimp
      rw [f.map_rAct, g.map_lAct', rtmul_balanced])

@[simp]
private theorem relTensorMapLM_rtmul
    {C₁ C₁' : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ C₂' : StarAlgCorrespondence.{u₂, u₃, w} B C}
    (f : StarAlgCorrespondenceHom C₁ C₁')
    (g : StarAlgCorrespondenceHom C₂ C₂')
    (x : C₁.H) (y : C₂.H) :
    relTensorMapLM f g (rtmul C₁ C₂ x y) = rtmul C₁' C₂' (f x) (g y) :=
  RelativeTensor.lift_rtmul _ _ x y

/-- Map on relative tensor induced by correspondence 2-morphisms `f : C₁ → C₁'` and `g : C₂ → C₂'`. -/
def relTensorMap
    {C₁ C₁' : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ C₂' : StarAlgCorrespondence.{u₂, u₃, w} B C}
    (f : StarAlgCorrespondenceHom C₁ C₁')
    (g : StarAlgCorrespondenceHom C₂ C₂') :
    StarAlgCorrespondenceHom (relTensor C₁ C₂) (relTensor C₁' C₂') :=
  StarAlgCorrespondenceHom.mk
    (relTensorMapLM f g)
    (fun a q => by
      suffices h : (relTensorMapLM f g).comp (relTensorLeftMap C₁ C₂ a) =
          (relTensorLeftMap C₁' C₂' a).comp (relTensorMapLM f g) from
        LinearMap.congr_fun h q
      apply RelativeTensor.ext
      intro x y
      simp [f.map_lAct])
    (fun q c => by
      suffices h : (relTensorMapLM f g).comp (relTensorRightMap C₁ C₂ c) =
          (relTensorRightMap C₁' C₂' c).comp (relTensorMapLM f g) from
        LinearMap.congr_fun h q
      apply RelativeTensor.ext
      intro x y
      simp [g.map_rAct])

@[simp]
theorem relTensorMap_rtmul
    {C₁ C₁' : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ C₂' : StarAlgCorrespondence.{u₂, u₃, w} B C}
    (f : StarAlgCorrespondenceHom C₁ C₁')
    (g : StarAlgCorrespondenceHom C₂ C₂')
    (x : C₁.H) (y : C₂.H) :
    relTensorMap f g (rtmul C₁ C₂ x y) = rtmul C₁' C₂' (f x) (g y) :=
  relTensorMapLM_rtmul f g x y

@[simp]
private theorem relTensorMap_toLinearMap
    {C₁ C₁' : StarAlgCorrespondence.{u₁, u₂, v} A B}
    {C₂ C₂' : StarAlgCorrespondence.{u₂, u₃, w} B C}
    (f : StarAlgCorrespondenceHom C₁ C₁')
    (g : StarAlgCorrespondenceHom C₂ C₂') :
    (relTensorMap f g).toLinearMap = relTensorMapLM f g :=
  rfl

private def assocToHomInner
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    RelativeTensorAlgebraic C₁ C₂ →ₗ[ℂ]
      C₃.H →ₗ[ℂ] RelativeTensorAlgebraic C₁ (relTensor C₂ C₃) :=
  RelativeTensor.lift
    { toFun := fun x =>
        { toFun := fun y => (rtmul C₁ (relTensor C₂ C₃) x).comp (rtmul C₂ C₃ y)
          map_add' := fun y₁ y₂ => by
            ext z; dsimp; rw [rtmul_add_left, rtmul_add_right]
          map_smul' := fun s y => by
            ext z; dsimp; rw [rtmul_smul_left, rtmul_smul_right] }
      map_add' := fun x₁ x₂ => by
        ext y z; dsimp; rw [rtmul_add_left]
      map_smul' := fun s x => by
        ext y z; dsimp; rw [rtmul_smul_left] }
    (fun x b y => by
      ext z; dsimp
      exact rtmul_balanced C₁ (relTensor C₂ C₃) x b (rtmul C₂ C₃ y z))

private def assocInvInnerFlip
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    RelativeTensorAlgebraic C₂ C₃ →ₗ[ℂ]
      C₁.H →ₗ[ℂ] RelativeTensorAlgebraic (relTensor C₁ C₂) C₃ :=
  RelativeTensor.lift
    { toFun := fun y =>
        { toFun := fun z =>
            { toFun := fun x => rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z
              map_add' := fun x₁ x₂ => by rw [rtmul_add_left, rtmul_add_left]
              map_smul' := fun s x => by rw [RingHom.id_apply, rtmul_smul_left, rtmul_smul_left] }
          map_add' := fun z₁ z₂ => by ext x; dsimp; rw [rtmul_add_right]
          map_smul' := fun s z => by ext x; dsimp; rw [rtmul_smul_right] }
      map_add' := fun y₁ y₂ => by
        ext z x; dsimp; rw [rtmul_add_right, rtmul_add_left]
      map_smul' := fun s y => by
        ext z x; dsimp; rw [rtmul_smul_right, rtmul_smul_left] }
    (fun y c z => by
      ext x; dsimp
      rw [← relTensor_rAct_rtmul C₁ C₂ x y c, rtmul_balanced (relTensor C₁ C₂) C₃])

private theorem assocToLM_hbal
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D)
    (q : (relTensor C₁ C₂).H) (c : C) (z : C₃.H) :
    assocToHomInner C₁ C₂ C₃ ((relTensor C₁ C₂).rAct q c) z =
      assocToHomInner C₁ C₂ C₃ q (C₃.lAct c z) := by
  suffices h : ((assocToHomInner C₁ C₂ C₃).flip z).comp
      (relTensorRightMap C₁ C₂ c) =
      (assocToHomInner C₁ C₂ C₃).flip (C₃.lAct c z) from
    LinearMap.congr_fun h q
  apply RelativeTensor.ext
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, assocToHomInner,
    relTensorRightMap_rtmul, RelativeTensor.lift_rtmul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [rtmul_balanced C₂ C₃ y c z]

private def assocToLM
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    RelativeTensorAlgebraic (relTensor C₁ C₂) C₃ →ₗ[ℂ]
      RelativeTensorAlgebraic C₁ (relTensor C₂ C₃) :=
  RelativeTensor.lift (assocToHomInner C₁ C₂ C₃) (assocToLM_hbal C₁ C₂ C₃)

private theorem assocInvLM_hbal
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D)
    (x : C₁.H) (b : B) (q : (relTensor C₂ C₃).H) :
    (assocInvInnerFlip C₁ C₂ C₃).flip (C₁.rAct x b) q =
      (assocInvInnerFlip C₁ C₂ C₃).flip x ((relTensor C₂ C₃).lAct b q) := by
  suffices h : ((assocInvInnerFlip C₁ C₂ C₃).flip (C₁.rAct x b)) =
      ((assocInvInnerFlip C₁ C₂ C₃).flip x).comp (relTensorLeftMap C₂ C₃ b) from
    LinearMap.congr_fun h q
  apply RelativeTensor.ext
  intro y z
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, assocInvInnerFlip,
    relTensorLeftMap_rtmul, RelativeTensor.lift_rtmul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [rtmul_balanced C₁ C₂ x b y]

private def assocInvLM
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    RelativeTensorAlgebraic C₁ (relTensor C₂ C₃) →ₗ[ℂ]
      RelativeTensorAlgebraic (relTensor C₁ C₂) C₃ :=
  RelativeTensor.lift ((assocInvInnerFlip C₁ C₂ C₃).flip) (assocInvLM_hbal C₁ C₂ C₃)

@[simp]
private theorem assocToLM_rtmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D)
    (x : C₁.H) (y : C₂.H) (z : C₃.H) :
    assocToLM C₁ C₂ C₃ (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z) =
      rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z) := by
  rw [assocToLM, RelativeTensor.lift_rtmul]
  dsimp [assocToHomInner]
  rw [RelativeTensor.lift_rtmul]
  rfl

@[simp]
private theorem assocInvLM_rtmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D)
    (x : C₁.H) (y : C₂.H) (z : C₃.H) :
    assocInvLM C₁ C₂ C₃ (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z)) =
      rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z := by
  rw [assocInvLM, RelativeTensor.lift_rtmul, LinearMap.flip_apply]
  dsimp [assocInvInnerFlip]
  rw [RelativeTensor.lift_rtmul]
  rfl

/-- Associator `(C₁ ⊗_B C₂) ⊗_C C₃ ≃ C₁ ⊗_B (C₂ ⊗_C C₃)` for algebraic correspondences. -/
def relTensor_assoc
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    StarAlgCorrespondenceEquiv
      (relTensor (relTensor C₁ C₂) C₃)
      (relTensor C₁ (relTensor C₂ C₃)) :=
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.mk
      (assocToLM C₁ C₂ C₃)
      (fun a q => by
        suffices h : (assocToLM C₁ C₂ C₃).comp (relTensorLeftMap (relTensor C₁ C₂) C₃ a) =
            (relTensorLeftMap C₁ (relTensor C₂ C₃) a).comp (assocToLM C₁ C₂ C₃) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro p z
        suffices h' : ((LinearMap.compr₂ (rtmul (relTensor C₁ C₂) C₃)
            ((assocToLM C₁ C₂ C₃).comp (relTensorLeftMap (relTensor C₁ C₂) C₃ a))).flip z) =
            ((LinearMap.compr₂ (rtmul (relTensor C₁ C₂) C₃)
            ((relTensorLeftMap C₁ (relTensor C₂ C₃) a).comp (assocToLM C₁ C₂ C₃))).flip z) from
          LinearMap.congr_fun h' p
        apply RelativeTensor.ext; intro x y
        change assocToLM C₁ C₂ C₃ (relTensorLeftMap (relTensor C₁ C₂) C₃ a
            (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z)) =
          relTensorLeftMap C₁ (relTensor C₂ C₃) a
            (assocToLM C₁ C₂ C₃ (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z))
        rw [relTensorLeftMap_rtmul, relTensor_lAct_rtmul, assocToLM_rtmul,
          assocToLM_rtmul, relTensorLeftMap_rtmul])
      (fun q d => by
        suffices h : (assocToLM C₁ C₂ C₃).comp (relTensorRightMap (relTensor C₁ C₂) C₃ d) =
            (relTensorRightMap C₁ (relTensor C₂ C₃) d).comp (assocToLM C₁ C₂ C₃) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro p z
        suffices h' : ((LinearMap.compr₂ (rtmul (relTensor C₁ C₂) C₃)
            ((assocToLM C₁ C₂ C₃).comp (relTensorRightMap (relTensor C₁ C₂) C₃ d))).flip z) =
            ((LinearMap.compr₂ (rtmul (relTensor C₁ C₂) C₃)
            ((relTensorRightMap C₁ (relTensor C₂ C₃) d).comp (assocToLM C₁ C₂ C₃))).flip z) from
          LinearMap.congr_fun h' p
        apply RelativeTensor.ext; intro x y
        change assocToLM C₁ C₂ C₃ (relTensorRightMap (relTensor C₁ C₂) C₃ d
            (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z)) =
          relTensorRightMap C₁ (relTensor C₂ C₃) d
            (assocToLM C₁ C₂ C₃ (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z))
        rw [relTensorRightMap_rtmul, assocToLM_rtmul, assocToLM_rtmul,
          relTensorRightMap_rtmul, relTensor_rAct_rtmul]))
    (StarAlgCorrespondenceHom.mk
      (assocInvLM C₁ C₂ C₃)
      (fun a q => by
        suffices h : (assocInvLM C₁ C₂ C₃).comp (relTensorLeftMap C₁ (relTensor C₂ C₃) a) =
            (relTensorLeftMap (relTensor C₁ C₂) C₃ a).comp (assocInvLM C₁ C₂ C₃) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro x p
        suffices h' : ((assocInvLM C₁ C₂ C₃).comp (relTensorLeftMap C₁ (relTensor C₂ C₃) a)).comp
            (rtmul C₁ (relTensor C₂ C₃) x) =
            ((relTensorLeftMap (relTensor C₁ C₂) C₃ a).comp (assocInvLM C₁ C₂ C₃)).comp
              (rtmul C₁ (relTensor C₂ C₃) x) from
          LinearMap.congr_fun h' p
        apply RelativeTensor.ext; intro y z
        change assocInvLM C₁ C₂ C₃ (relTensorLeftMap C₁ (relTensor C₂ C₃) a
            (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z))) =
          relTensorLeftMap (relTensor C₁ C₂) C₃ a
            (assocInvLM C₁ C₂ C₃ (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z)))
        rw [relTensorLeftMap_rtmul, assocInvLM_rtmul, assocInvLM_rtmul,
          relTensorLeftMap_rtmul, relTensor_lAct_rtmul])
      (fun q d => by
        suffices h : (assocInvLM C₁ C₂ C₃).comp (relTensorRightMap C₁ (relTensor C₂ C₃) d) =
            (relTensorRightMap (relTensor C₁ C₂) C₃ d).comp (assocInvLM C₁ C₂ C₃) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro x p
        suffices h' : ((assocInvLM C₁ C₂ C₃).comp (relTensorRightMap C₁ (relTensor C₂ C₃) d)).comp
            (rtmul C₁ (relTensor C₂ C₃) x) =
            ((relTensorRightMap (relTensor C₁ C₂) C₃ d).comp (assocInvLM C₁ C₂ C₃)).comp
              (rtmul C₁ (relTensor C₂ C₃) x) from
          LinearMap.congr_fun h' p
        apply RelativeTensor.ext; intro y z
        change assocInvLM C₁ C₂ C₃ (relTensorRightMap C₁ (relTensor C₂ C₃) d
            (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z))) =
          relTensorRightMap (relTensor C₁ C₂) C₃ d
            (assocInvLM C₁ C₂ C₃ (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z)))
        rw [relTensorRightMap_rtmul, relTensor_rAct_rtmul, assocInvLM_rtmul,
          assocInvLM_rtmul, relTensorRightMap_rtmul]))
    (by
      apply StarAlgCorrespondenceHom.ext; intro q
      suffices h : (assocInvLM C₁ C₂ C₃).comp (assocToLM C₁ C₂ C₃) = LinearMap.id from
        LinearMap.congr_fun h q
      apply RelativeTensor.ext; intro p z
      suffices h' : (LinearMap.compr₂ (rtmul (relTensor C₁ C₂) C₃)
          ((assocInvLM C₁ C₂ C₃).comp (assocToLM C₁ C₂ C₃))).flip z =
          (LinearMap.compr₂ (rtmul (relTensor C₁ C₂) C₃) LinearMap.id).flip z from
        LinearMap.congr_fun h' p
      apply RelativeTensor.ext; intro x y
      change assocInvLM C₁ C₂ C₃ (assocToLM C₁ C₂ C₃
          (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z)) =
        rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z
      rw [assocToLM_rtmul, assocInvLM_rtmul])
    (by
      apply StarAlgCorrespondenceHom.ext; intro q
      suffices h : (assocToLM C₁ C₂ C₃).comp (assocInvLM C₁ C₂ C₃) = LinearMap.id from
        LinearMap.congr_fun h q
      apply RelativeTensor.ext; intro x p
      suffices h' : ((assocToLM C₁ C₂ C₃).comp (assocInvLM C₁ C₂ C₃)).comp
          (rtmul C₁ (relTensor C₂ C₃) x) =
          LinearMap.id.comp (rtmul C₁ (relTensor C₂ C₃) x) from
        LinearMap.congr_fun h' p
      apply RelativeTensor.ext; intro y z
      change assocToLM C₁ C₂ C₃ (assocInvLM C₁ C₂ C₃
          (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z))) =
        rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z)
      rw [assocInvLM_rtmul, assocToLM_rtmul])

@[simp]
theorem relTensor_assoc_rtmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D)
    (x : C₁.H) (y : C₂.H) (z : C₃.H) :
    (relTensor_assoc C₁ C₂ C₃).toHom (rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z) =
      rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z) :=
  rfl

@[simp]
theorem relTensor_assoc_symm_rtmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D)
    (x : C₁.H) (y : C₂.H) (z : C₃.H) :
    (relTensor_assoc C₁ C₂ C₃).invHom (rtmul C₁ (relTensor C₂ C₃) x (rtmul C₂ C₃ y z)) =
      rtmul (relTensor C₁ C₂) C₃ (rtmul C₁ C₂ x y) z :=
  assocInvLM_rtmul C₁ C₂ C₃ x y z

@[simp]
private theorem relTensor_assoc_toHom_toLinearMap
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    (relTensor_assoc C₁ C₂ C₃).toHom.toLinearMap = assocToLM C₁ C₂ C₃ :=
  rfl

@[simp]
private theorem relTensor_assoc_invHom_toLinearMap
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    (C₁ : StarAlgCorrespondence.{u₁, u₂, v} A B)
    (C₂ : StarAlgCorrespondence.{u₂, u₃, v} B C)
    (C₃ : StarAlgCorrespondence.{u₃, _, v} C D) :
    (relTensor_assoc C₁ C₂ C₃).invHom.toLinearMap = assocInvLM C₁ C₂ C₃ :=
  rfl

private def lidInner (C₁ : StarAlgCorrespondence.{u₁, u₂, u₁} A B) :
    (StarAlgCorrespondence.identity A).H →ₗ[ℂ] C₁.H →ₗ[ℂ] C₁.H where
  toFun a :=
    { toFun := fun x => C₁.lAct a x
      map_add' := fun x₁ x₂ => C₁.lAct_apply_add a x₁ x₂
      map_smul' := fun s x => C₁.lAct_apply_smul a s x }
  map_add' a₁ a₂ := by
    ext x
    change C₁.lAct ((a₁ : A) + (a₂ : A)) x = C₁.lAct a₁ x + C₁.lAct a₂ x
    exact C₁.lAct_add a₁ a₂ x
  map_smul' s a := by
    ext x
    change C₁.lAct (s • (a : A)) x = s • C₁.lAct a x
    exact C₁.lAct_smul s a x

private theorem lid_hbal (C₁ : StarAlgCorrespondence.{u₁, u₂, u₁} A B)
    (a₁ : (StarAlgCorrespondence.identity A).H) (a₂ : A) (x : C₁.H) :
    lidInner C₁ ((StarAlgCorrespondence.identity A).rAct a₁ a₂) x =
      lidInner C₁ a₁ (C₁.lAct a₂ x) := by
  change C₁.lAct ((a₁ : A) * a₂) x = C₁.lAct a₁ (C₁.lAct a₂ x)
  exact C₁.lAct_mul a₁ a₂ x

private def lidLM (C₁ : StarAlgCorrespondence.{u₁, u₂, u₁} A B) :
    RelativeTensorAlgebraic (StarAlgCorrespondence.identity A) C₁ →ₗ[ℂ] C₁.H :=
  RelativeTensor.lift (lidInner C₁) (lid_hbal C₁)

@[simp]
private theorem lidLM_rtmul (C₁ : StarAlgCorrespondence.{u₁, u₂, u₁} A B)
    (a : A) (x : C₁.H) :
    lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ a x) = C₁.lAct a x := by
  rw [lidLM, RelativeTensor.lift_rtmul]
  rfl

/-- Left unitor `A ⊗_A C₁ ≃ C₁`. -/
def relTensor_lid (C₁ : StarAlgCorrespondence.{u₁, u₂, u₁} A B) :
    StarAlgCorrespondenceEquiv
      (relTensor (StarAlgCorrespondence.identity A) C₁) C₁ :=
  let oneA : (StarAlgCorrespondence.identity A).H := (1 : A)
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.mk
      (lidLM C₁)
      (fun a q => by
        suffices h : (lidLM C₁).comp (relTensorLeftMap (StarAlgCorrespondence.identity A) C₁ a) =
            (C₁.lAction a).comp (lidLM C₁) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro a' x
        change lidLM C₁ (relTensorLeftMap (StarAlgCorrespondence.identity A) C₁ a
            (rtmul (StarAlgCorrespondence.identity A) C₁ a' x)) =
          C₁.lAct a (lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ a' x))
        rw [relTensorLeftMap_rtmul, StarAlgCorrespondence.identity_lAct]
        change lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ (a * (a' : A)) x) =
          C₁.lAct a (lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ (a' : A) x))
        rw [lidLM_rtmul, lidLM_rtmul, C₁.lAct_mul])
      (fun q b => by
        suffices h : (lidLM C₁).comp (relTensorRightMap (StarAlgCorrespondence.identity A) C₁ b) =
            (C₁.rAction (MulOpposite.op b)).comp (lidLM C₁) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro a' x
        change lidLM C₁ (relTensorRightMap (StarAlgCorrespondence.identity A) C₁ b
            (rtmul (StarAlgCorrespondence.identity A) C₁ a' x)) =
          C₁.rAct (lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ a' x)) b
        rw [relTensorRightMap_rtmul]
        rw [lidLM_rtmul, lidLM_rtmul, C₁.lAct_rAct]))
    (StarAlgCorrespondenceHom.mk
      { toFun := fun x => rtmul (StarAlgCorrespondence.identity A) C₁ oneA x
        map_add' := fun x₁ x₂ => by rw [rtmul_add_right]
        map_smul' := fun s x => by rw [rtmul_smul_right]; rfl }
      (fun a x => by
        change rtmul (StarAlgCorrespondence.identity A) C₁ oneA (C₁.lAct a x) =
          rtmul (StarAlgCorrespondence.identity A) C₁ ((StarAlgCorrespondence.identity A).lAct a oneA) x
        have h := rtmul_balanced (StarAlgCorrespondence.identity A) C₁ oneA a x
        change rtmul (StarAlgCorrespondence.identity A) C₁ ((1 : A) * a) x =
          rtmul (StarAlgCorrespondence.identity A) C₁ oneA (C₁.lAct a x) at h
        rw [← h, StarAlgCorrespondence.identity_lAct]
        change rtmul (StarAlgCorrespondence.identity A) C₁ ((1 : A) * a) x =
          rtmul (StarAlgCorrespondence.identity A) C₁ (a * (1 : A)) x
        rw [one_mul, mul_one])
      (fun x b => by
        change rtmul (StarAlgCorrespondence.identity A) C₁ oneA (C₁.rAct x b) =
          (relTensor (StarAlgCorrespondence.identity A) C₁).rAct
            (rtmul (StarAlgCorrespondence.identity A) C₁ oneA x) b
        rw [relTensor_rAct_rtmul]))
    (by
      apply StarAlgCorrespondenceHom.ext; intro q
      suffices h : (StarAlgCorrespondenceHom.comp _ _).toLinearMap = LinearMap.id from
        LinearMap.congr_fun h q
      apply RelativeTensor.ext; intro a x
      change rtmul (StarAlgCorrespondence.identity A) C₁ (1 : A)
          (lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ (a : A) x)) =
        rtmul (StarAlgCorrespondence.identity A) C₁ (a : A) x
      rw [lidLM_rtmul]
      have h := rtmul_balanced (StarAlgCorrespondence.identity A) C₁ (1 : A) a x
      simpa [StarAlgCorrespondence.identity_rAct] using h.symm)
    (by
      apply StarAlgCorrespondenceHom.ext; intro x
      change lidLM C₁ (rtmul (StarAlgCorrespondence.identity A) C₁ (1 : A) x) = x
      rw [lidLM_rtmul, C₁.lAct_one])

@[simp]
theorem relTensor_lid_rtmul (C₁ : StarAlgCorrespondence.{u₁, u₂, u₁} A B) (a : A) (x : C₁.H) :
    (relTensor_lid C₁).toHom (rtmul (StarAlgCorrespondence.identity A) C₁ a x) = C₁.lAct a x :=
  lidLM_rtmul C₁ a x

private def ridInner (C₁ : StarAlgCorrespondence.{u₁, u₂, u₂} A B) :
    C₁.H →ₗ[ℂ] (StarAlgCorrespondence.identity B).H →ₗ[ℂ] C₁.H where
  toFun x :=
    { toFun := fun b => C₁.rAct x b
      map_add' := fun b₁ b₂ => C₁.rAct_add x b₁ b₂
      map_smul' := fun s b => C₁.rAct_smul x s b }
  map_add' x₁ x₂ := by ext b; exact C₁.rAct_apply_add x₁ x₂ b
  map_smul' s x := by ext b; exact C₁.rAct_apply_smul s x b

private theorem rid_hbal (C₁ : StarAlgCorrespondence.{u₁, u₂, u₂} A B)
    (x : C₁.H) (b₁ : B) (b₂ : (StarAlgCorrespondence.identity B).H) :
    ridInner C₁ (C₁.rAct x b₁) b₂ =
      ridInner C₁ x ((StarAlgCorrespondence.identity B).lAct b₁ b₂) := by
  change C₁.rAct (C₁.rAct x b₁) b₂ = C₁.rAct x (b₁ * (b₂ : B))
  exact (C₁.rAct_mul x b₁ b₂).symm

private def ridLM (C₁ : StarAlgCorrespondence.{u₁, u₂, u₂} A B) :
    RelativeTensorAlgebraic C₁ (StarAlgCorrespondence.identity B) →ₗ[ℂ] C₁.H :=
  RelativeTensor.lift (ridInner C₁) (rid_hbal C₁)

@[simp]
private theorem ridLM_rtmul (C₁ : StarAlgCorrespondence.{u₁, u₂, u₂} A B)
    (x : C₁.H) (b : B) :
    ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x b) = C₁.rAct x b := by
  rw [ridLM, RelativeTensor.lift_rtmul]
  rfl

/-- Right unitor `C₁ ⊗_B B ≃ C₁`. -/
def relTensor_rid (C₁ : StarAlgCorrespondence.{u₁, u₂, u₂} A B) :
    StarAlgCorrespondenceEquiv
      (relTensor C₁ (StarAlgCorrespondence.identity B)) C₁ :=
  let oneB : (StarAlgCorrespondence.identity B).H := (1 : B)
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.mk
      (ridLM C₁)
      (fun a q => by
        suffices h : (ridLM C₁).comp (relTensorLeftMap C₁ (StarAlgCorrespondence.identity B) a) =
            (C₁.lAction a).comp (ridLM C₁) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro x b
        change ridLM C₁ (relTensorLeftMap C₁ (StarAlgCorrespondence.identity B) a
            (rtmul C₁ (StarAlgCorrespondence.identity B) x b)) =
          C₁.lAct a (ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x b))
        rw [relTensorLeftMap_rtmul]
        rw [ridLM_rtmul, ridLM_rtmul, C₁.lAct_rAct])
      (fun q b' => by
        suffices h : (ridLM C₁).comp (relTensorRightMap C₁ (StarAlgCorrespondence.identity B) b') =
            (C₁.rAction (MulOpposite.op b')).comp (ridLM C₁) from
          LinearMap.congr_fun h q
        apply RelativeTensor.ext; intro x b
        change ridLM C₁ (relTensorRightMap C₁ (StarAlgCorrespondence.identity B) b'
            (rtmul C₁ (StarAlgCorrespondence.identity B) x b)) =
          C₁.rAct (ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x b)) b'
        rw [relTensorRightMap_rtmul, StarAlgCorrespondence.identity_rAct]
        change ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x ((b : B) * b')) =
          C₁.rAct (ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x (b : B))) b'
        rw [ridLM_rtmul, ridLM_rtmul, C₁.rAct_mul]))
    (StarAlgCorrespondenceHom.mk
      { toFun := fun x => rtmul C₁ (StarAlgCorrespondence.identity B) x oneB
        map_add' := fun x₁ x₂ => by rw [rtmul_add_left]
        map_smul' := fun s x => by rw [rtmul_smul_left]; rfl }
      (fun a x => by
        change rtmul C₁ (StarAlgCorrespondence.identity B) (C₁.lAct a x) oneB =
          (relTensor C₁ (StarAlgCorrespondence.identity B)).lAct a
            (rtmul C₁ (StarAlgCorrespondence.identity B) x oneB)
        rw [relTensor_lAct_rtmul])
      (fun x b => by
        change rtmul C₁ (StarAlgCorrespondence.identity B) (C₁.rAct x b) oneB =
          rtmul C₁ (StarAlgCorrespondence.identity B) x ((StarAlgCorrespondence.identity B).rAct oneB b)
        have h := rtmul_balanced C₁ (StarAlgCorrespondence.identity B) x b oneB
        change rtmul C₁ (StarAlgCorrespondence.identity B) (C₁.rAct x b) oneB =
          rtmul C₁ (StarAlgCorrespondence.identity B) x (b * (1 : B)) at h
        rw [h, StarAlgCorrespondence.identity_rAct]
        change rtmul C₁ (StarAlgCorrespondence.identity B) x (b * (1 : B)) =
          rtmul C₁ (StarAlgCorrespondence.identity B) x ((1 : B) * b)
        rw [mul_one, one_mul]))
    (by
      apply StarAlgCorrespondenceHom.ext; intro q
      suffices h : (StarAlgCorrespondenceHom.comp _ _).toLinearMap = LinearMap.id from
        LinearMap.congr_fun h q
      apply RelativeTensor.ext; intro x b
      change rtmul C₁ (StarAlgCorrespondence.identity B)
          (ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x (b : B))) (1 : B) =
        rtmul C₁ (StarAlgCorrespondence.identity B) x (b : B)
      rw [ridLM_rtmul]
      have h := rtmul_balanced C₁ (StarAlgCorrespondence.identity B) x b (1 : B)
      simpa [StarAlgCorrespondence.identity_lAct] using h)
    (by
      apply StarAlgCorrespondenceHom.ext; intro x
      change ridLM C₁ (rtmul C₁ (StarAlgCorrespondence.identity B) x (1 : B)) = x
      rw [ridLM_rtmul, C₁.rAct_one])

@[simp]
theorem relTensor_rid_rtmul (C₁ : StarAlgCorrespondence.{u₁, u₂, u₂} A B) (x : C₁.H) (b : B) :
    (relTensor_rid C₁).toHom (rtmul C₁ (StarAlgCorrespondence.identity B) x b) = C₁.rAct x b :=
  ridLM_rtmul C₁ x b

end RelativeTensor

/-- Bundled unital `ℂ`-`*`-algebra object for the correspondence bicategory. -/
def StarAlgObj : Type (u + 1) :=
  Σ (carrier : Type u) (_ : Ring carrier) (_ : Algebra ℂ carrier), StarRing carrier

namespace StarAlgObj

def mk (carrier : Type u) [Ring carrier] [Algebra ℂ carrier] [StarRing carrier] :
    StarAlgObj.{u} :=
  ⟨carrier, inferInstance, inferInstance, inferInstance⟩

def carrier (X : StarAlgObj.{u}) : Type u := X.1

instance ring (X : StarAlgObj.{u}) : Ring X.carrier := X.2.1

instance algebra (X : StarAlgObj.{u}) : Algebra ℂ X.carrier := X.2.2.1

instance starRing (X : StarAlgObj.{u}) : StarRing X.carrier := X.2.2.2

end StarAlgObj

section BicategoryInstance

open CategoryTheory

/-- 1-morphism structure on `StarAlgObj`: an arrow `X ⟶ Y` is a `Y`-`X` correspondence. -/
instance instCategoryStructStarAlgObj : CategoryTheory.CategoryStruct.{u + 1} (StarAlgObj.{u}) where
  Hom X Y := StarAlgCorrespondence.{u, u, u} Y.carrier X.carrier
  id X := StarAlgCorrespondence.identity X.carrier
  comp f g := relTensor g f

instance (X Y : StarAlgObj.{u}) : CategoryTheory.CategoryStruct.{u} (X ⟶ Y) where
  Hom f g := StarAlgCorrespondenceHom f g
  id f := StarAlgCorrespondenceHom.id f
  comp f g := StarAlgCorrespondenceHom.comp g f

instance instHomCategoryStarAlgObj (X Y : StarAlgObj.{u}) :
    CategoryTheory.Category.{u} (X ⟶ Y) where
  id_comp _ := StarAlgCorrespondenceHom.ext fun _ => rfl
  comp_id _ := StarAlgCorrespondenceHom.ext fun _ => rfl
  assoc _ _ _ := StarAlgCorrespondenceHom.ext fun _ => rfl

/-- Helper converting a `StarAlgCorrespondenceEquiv` to a `CategoryTheory.Iso`. -/
def StarAlgCorrespondenceEquiv.toIso
    {X Y : StarAlgObj.{u}} {f g : X ⟶ Y}
    (e : StarAlgCorrespondenceEquiv f g) : f ≅ g where
  hom := e.toHom
  inv := e.invHom
  hom_inv_id := e.left_inv
  inv_hom_id := e.right_inv

/-- The bicategory of unital `ℂ`-`*`-algebras, `A`-`B` correspondences (oriented `B → A`),
and `A`-`B`-bilinear 2-morphisms, with pentagon and triangle coherence verified. -/
instance instBicategoryStarAlgObj : CategoryTheory.Bicategory.{u, u + 1} (StarAlgObj.{u}) where
  homCategory := instHomCategoryStarAlgObj
  whiskerLeft f _ _ η := relTensorMap η (StarAlgCorrespondenceHom.id f)
  whiskerRight η h := relTensorMap (StarAlgCorrespondenceHom.id h) η
  associator f g h := (relTensor_assoc h g f).symm.toIso
  leftUnitor f := (relTensor_rid f).toIso
  rightUnitor f := (relTensor_lid f).toIso
  whiskerLeft_id f g := by
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices h : (relTensorMap (StarAlgCorrespondenceHom.id g)
        (StarAlgCorrespondenceHom.id f)).toLinearMap = LinearMap.id from
      LinearMap.congr_fun h q
    apply RelativeTensor.ext; intro y x
    rw [relTensorMap_toLinearMap, relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply,
      StarAlgCorrespondenceHom.id_apply]
    rfl
  whiskerLeft_comp := fun {a b c} f {g h i} η θ => by
    let η' : StarAlgCorrespondenceHom g h := η
    let θ' : StarAlgCorrespondenceHom h i := θ
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hcomp : (relTensorMap (StarAlgCorrespondenceHom.comp θ' η')
        (StarAlgCorrespondenceHom.id f)).toLinearMap =
        ((relTensorMap θ' (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
          (relTensorMap η' (StarAlgCorrespondenceHom.id f)).toLinearMap) from
      LinearMap.congr_fun hcomp q
    apply RelativeTensor.ext; intro y x
    simp only [relTensorMap_toLinearMap, LinearMap.comp_apply]
    rw [relTensorMapLM_rtmul, relTensorMapLM_rtmul, relTensorMapLM_rtmul,
      StarAlgCorrespondenceHom.comp_apply, StarAlgCorrespondenceHom.id_apply,
      StarAlgCorrespondenceHom.id_apply]
  id_whiskerLeft := fun {a b f g} η => by
    let η' : StarAlgCorrespondenceHom f g := η
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices h : (relTensorMap η' (StarAlgCorrespondenceHom.id (StarAlgCorrespondence.identity a.carrier))).toLinearMap =
        ((relTensor_rid g).invHom.toLinearMap.comp
          (η'.toLinearMap.comp (relTensor_rid f).toHom.toLinearMap)) from
      LinearMap.congr_fun h q
    apply RelativeTensor.ext; intro y a'
    change relTensorMapLM η' (StarAlgCorrespondenceHom.id (StarAlgCorrespondence.identity a.carrier))
        (rtmul f (StarAlgCorrespondence.identity a.carrier) y a') =
      rtmul g (StarAlgCorrespondence.identity a.carrier)
        (η' (ridLM f (rtmul f (StarAlgCorrespondence.identity a.carrier) y a'))) (1 : a.carrier)
    rw [relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, ridLM_rtmul, η'.map_rAct]
    have hbal := rtmul_balanced g (StarAlgCorrespondence.identity a.carrier) (η' y) a' (1 : a.carrier)
    rw [StarAlgCorrespondence.identity_lAct, mul_one] at hbal
    exact hbal.symm
  comp_whiskerLeft := fun {a b c d} f g {h h'} η => by
    let η' : StarAlgCorrespondenceHom h h' := η
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : (relTensorMap η' (StarAlgCorrespondenceHom.id (relTensor g f))).toLinearMap =
        ((relTensor_assoc h' g f).toHom.toLinearMap.comp
          ((relTensorMap (relTensorMap η' (StarAlgCorrespondenceHom.id g))
            (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
            (relTensor_assoc h g f).invHom.toLinearMap)) from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro z p
    suffices hh' : ((relTensorMap η' (StarAlgCorrespondenceHom.id (relTensor g f))).toLinearMap).comp
        (rtmul h (relTensor g f) z) =
        ((relTensor_assoc h' g f).toHom.toLinearMap.comp
          ((relTensorMap (relTensorMap η' (StarAlgCorrespondenceHom.id g))
            (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
            (relTensor_assoc h g f).invHom.toLinearMap)).comp (rtmul h (relTensor g f) z) from
      LinearMap.congr_fun hh' p
    apply RelativeTensor.ext; intro y x
    change relTensorMapLM η' (StarAlgCorrespondenceHom.id (relTensor g f))
        (rtmul h (relTensor g f) z (rtmul g f y x)) =
      assocToLM h' g f (relTensorMapLM (relTensorMap η' (StarAlgCorrespondenceHom.id g))
        (StarAlgCorrespondenceHom.id f) (assocInvLM h g f
          (rtmul h (relTensor g f) z (rtmul g f y x))))
    rw [relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, assocInvLM_rtmul,
      relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply,
      relTensorMap_rtmul, StarAlgCorrespondenceHom.id_apply, assocToLM_rtmul]
  id_whiskerRight := fun {a b c} f g => by
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices h : (relTensorMap (StarAlgCorrespondenceHom.id g)
        (StarAlgCorrespondenceHom.id f)).toLinearMap = LinearMap.id from
      LinearMap.congr_fun h q
    apply RelativeTensor.ext; intro y x
    rw [relTensorMap_toLinearMap, relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply,
      StarAlgCorrespondenceHom.id_apply]
    rfl
  comp_whiskerRight := fun {a b c} {f g h} η θ i => by
    let η' : StarAlgCorrespondenceHom f g := η
    let θ' : StarAlgCorrespondenceHom g h := θ
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : (relTensorMap (StarAlgCorrespondenceHom.id i)
        (StarAlgCorrespondenceHom.comp θ' η')).toLinearMap =
        ((relTensorMap (StarAlgCorrespondenceHom.id i) θ').toLinearMap.comp
          (relTensorMap (StarAlgCorrespondenceHom.id i) η').toLinearMap) from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro y x
    simp only [relTensorMap_toLinearMap, LinearMap.comp_apply]
    rw [relTensorMapLM_rtmul, relTensorMapLM_rtmul, relTensorMapLM_rtmul,
      StarAlgCorrespondenceHom.comp_apply, StarAlgCorrespondenceHom.id_apply,
      StarAlgCorrespondenceHom.id_apply]
  whiskerRight_id := fun {a b f g} η => by
    let η' : StarAlgCorrespondenceHom f g := η
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices h : (relTensorMap (StarAlgCorrespondenceHom.id (StarAlgCorrespondence.identity b.carrier))
        η').toLinearMap =
        ((relTensor_lid g).invHom.toLinearMap.comp
          (η'.toLinearMap.comp (relTensor_lid f).toHom.toLinearMap)) from
      LinearMap.congr_fun h q
    apply RelativeTensor.ext; intro b' x
    change relTensorMapLM (StarAlgCorrespondenceHom.id (StarAlgCorrespondence.identity b.carrier)) η'
        (rtmul (StarAlgCorrespondence.identity b.carrier) f b' x) =
      rtmul (StarAlgCorrespondence.identity b.carrier) g (1 : b.carrier)
        (η' (lidLM f (rtmul (StarAlgCorrespondence.identity b.carrier) f b' x)))
    rw [relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, lidLM_rtmul, η'.map_lAct]
    have hbal := rtmul_balanced (StarAlgCorrespondence.identity b.carrier) g (1 : b.carrier) b' (η' x)
    rw [StarAlgCorrespondence.identity_rAct, one_mul] at hbal
    exact hbal
  whiskerRight_comp := fun {a b c d} {f f'} η g h => by
    let η' : StarAlgCorrespondenceHom f f' := η
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : (relTensorMap (StarAlgCorrespondenceHom.id (relTensor h g)) η').toLinearMap =
        ((relTensor_assoc h g f').invHom.toLinearMap.comp
          ((relTensorMap (StarAlgCorrespondenceHom.id h)
            (relTensorMap (StarAlgCorrespondenceHom.id g) η')).toLinearMap.comp
            (relTensor_assoc h g f).toHom.toLinearMap)) from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro p x
    suffices hh' : (LinearMap.compr₂ (rtmul (relTensor h g) f)
        (relTensorMap (StarAlgCorrespondenceHom.id (relTensor h g)) η').toLinearMap).flip x =
        (LinearMap.compr₂ (rtmul (relTensor h g) f)
        ((relTensor_assoc h g f').invHom.toLinearMap.comp
          ((relTensorMap (StarAlgCorrespondenceHom.id h)
            (relTensorMap (StarAlgCorrespondenceHom.id g) η')).toLinearMap.comp
            (relTensor_assoc h g f).toHom.toLinearMap))).flip x from
      LinearMap.congr_fun hh' p
    apply RelativeTensor.ext; intro z y
    change relTensorMapLM (StarAlgCorrespondenceHom.id (relTensor h g)) η'
        (rtmul (relTensor h g) f (rtmul h g z y) x) =
      assocInvLM h g f' (relTensorMapLM (StarAlgCorrespondenceHom.id h)
        (relTensorMap (StarAlgCorrespondenceHom.id g) η')
        (assocToLM h g f (rtmul (relTensor h g) f (rtmul h g z y) x)))
    rw [relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, assocToLM_rtmul,
      relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, relTensorMap_rtmul,
      StarAlgCorrespondenceHom.id_apply, assocInvLM_rtmul]
  whisker_assoc := fun {a b c d} f {g g'} η h => by
    let η' : StarAlgCorrespondenceHom g g' := η
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : (relTensorMap (StarAlgCorrespondenceHom.id h)
        (relTensorMap η' (StarAlgCorrespondenceHom.id f))).toLinearMap =
        ((relTensor_assoc h g' f).toHom.toLinearMap.comp
          ((relTensorMap (relTensorMap (StarAlgCorrespondenceHom.id h) η')
            (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
            (relTensor_assoc h g f).invHom.toLinearMap)) from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro z p
    suffices hh' : ((relTensorMap (StarAlgCorrespondenceHom.id h)
        (relTensorMap η' (StarAlgCorrespondenceHom.id f))).toLinearMap).comp
        (rtmul h (relTensor g f) z) =
        ((relTensor_assoc h g' f).toHom.toLinearMap.comp
          ((relTensorMap (relTensorMap (StarAlgCorrespondenceHom.id h) η')
            (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
            (relTensor_assoc h g f).invHom.toLinearMap)).comp (rtmul h (relTensor g f) z) from
      LinearMap.congr_fun hh' p
    apply RelativeTensor.ext; intro y x
    change relTensorMapLM (StarAlgCorrespondenceHom.id h) (relTensorMap η' (StarAlgCorrespondenceHom.id f))
        (rtmul h (relTensor g f) z (rtmul g f y x)) =
      assocToLM h g' f (relTensorMapLM (relTensorMap (StarAlgCorrespondenceHom.id h) η')
        (StarAlgCorrespondenceHom.id f) (assocInvLM h g f
          (rtmul h (relTensor g f) z (rtmul g f y x))))
    rw [relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, relTensorMap_rtmul,
      StarAlgCorrespondenceHom.id_apply, assocInvLM_rtmul, relTensorMapLM_rtmul,
      StarAlgCorrespondenceHom.id_apply, relTensorMap_rtmul, StarAlgCorrespondenceHom.id_apply,
      assocToLM_rtmul]
  whisker_exchange := fun {a b c} {f g} {h i} η θ => by
    let η' : StarAlgCorrespondenceHom f g := η
    let θ' : StarAlgCorrespondenceHom h i := θ
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : ((relTensorMap (StarAlgCorrespondenceHom.id i) η').toLinearMap.comp
        (relTensorMap θ' (StarAlgCorrespondenceHom.id f)).toLinearMap) =
        ((relTensorMap θ' (StarAlgCorrespondenceHom.id g)).toLinearMap.comp
        (relTensorMap (StarAlgCorrespondenceHom.id h) η').toLinearMap) from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro y x
    simp only [relTensorMap_toLinearMap, LinearMap.comp_apply]
    rw [relTensorMapLM_rtmul, relTensorMapLM_rtmul, relTensorMapLM_rtmul, relTensorMapLM_rtmul,
      StarAlgCorrespondenceHom.id_apply, StarAlgCorrespondenceHom.id_apply,
      StarAlgCorrespondenceHom.id_apply, StarAlgCorrespondenceHom.id_apply]
  pentagon := fun {a b c d e} f g h i => by
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : ((relTensorMap (relTensor_assoc i h g).invHom (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
        ((relTensor_assoc i (relTensor h g) f).invHom.toLinearMap.comp
          (relTensorMap (StarAlgCorrespondenceHom.id i) (relTensor_assoc h g f).invHom).toLinearMap)) =
        ((relTensor_assoc (relTensor i h) g f).invHom.toLinearMap.comp
          (relTensor_assoc i h (relTensor g f)).invHom.toLinearMap) from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro w p
    suffices hh' : (((relTensorMap (relTensor_assoc i h g).invHom (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
        ((relTensor_assoc i (relTensor h g) f).invHom.toLinearMap.comp
          (relTensorMap (StarAlgCorrespondenceHom.id i) (relTensor_assoc h g f).invHom).toLinearMap))).comp
        (rtmul i (relTensor h (relTensor g f)) w) =
        ((relTensor_assoc (relTensor i h) g f).invHom.toLinearMap.comp
          (relTensor_assoc i h (relTensor g f)).invHom.toLinearMap).comp
        (rtmul i (relTensor h (relTensor g f)) w) from
      LinearMap.congr_fun hh' p
    apply RelativeTensor.ext; intro z p'
    suffices hh'' : ((((relTensorMap (relTensor_assoc i h g).invHom (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
        ((relTensor_assoc i (relTensor h g) f).invHom.toLinearMap.comp
          (relTensorMap (StarAlgCorrespondenceHom.id i) (relTensor_assoc h g f).invHom).toLinearMap))).comp
        (rtmul i (relTensor h (relTensor g f)) w)).comp (rtmul h (relTensor g f) z) =
        (((relTensor_assoc (relTensor i h) g f).invHom.toLinearMap.comp
          (relTensor_assoc i h (relTensor g f)).invHom.toLinearMap).comp
        (rtmul i (relTensor h (relTensor g f)) w)).comp (rtmul h (relTensor g f) z) from
      LinearMap.congr_fun hh'' p'
    apply RelativeTensor.ext; intro y x
    change relTensorMapLM (relTensor_assoc i h g).invHom (StarAlgCorrespondenceHom.id f)
        (assocInvLM i (relTensor h g) f (relTensorMapLM (StarAlgCorrespondenceHom.id i)
          (relTensor_assoc h g f).invHom
          (rtmul i (relTensor h (relTensor g f)) w (rtmul h (relTensor g f) z (rtmul g f y x))))) =
      assocInvLM (relTensor i h) g f (assocInvLM i h (relTensor g f)
        (rtmul i (relTensor h (relTensor g f)) w (rtmul h (relTensor g f) z (rtmul g f y x))))
    rw [relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply, relTensor_assoc_symm_rtmul,
      assocInvLM_rtmul, relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply,
      relTensor_assoc_symm_rtmul, assocInvLM_rtmul, assocInvLM_rtmul]
  triangle := fun {a b c} f g => by
    apply StarAlgCorrespondenceHom.ext; intro q
    suffices hh : ((relTensorMap (relTensor_rid g).toHom (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
        (relTensor_assoc g (StarAlgCorrespondence.identity b.carrier) f).invHom.toLinearMap) =
        (relTensorMap (StarAlgCorrespondenceHom.id g) (relTensor_lid f).toHom).toLinearMap from
      LinearMap.congr_fun hh q
    apply RelativeTensor.ext; intro y p
    suffices hh' : (((relTensorMap (relTensor_rid g).toHom (StarAlgCorrespondenceHom.id f)).toLinearMap.comp
        (relTensor_assoc g (StarAlgCorrespondence.identity b.carrier) f).invHom.toLinearMap)).comp
        (rtmul g (relTensor (StarAlgCorrespondence.identity b.carrier) f) y) =
        ((relTensorMap (StarAlgCorrespondenceHom.id g) (relTensor_lid f).toHom).toLinearMap).comp
        (rtmul g (relTensor (StarAlgCorrespondence.identity b.carrier) f) y) from
      LinearMap.congr_fun hh' p
    apply RelativeTensor.ext; intro b' x
    change relTensorMapLM (relTensor_rid g).toHom (StarAlgCorrespondenceHom.id f)
        (assocInvLM g (StarAlgCorrespondence.identity b.carrier) f
          (rtmul g (relTensor (StarAlgCorrespondence.identity b.carrier) f) y
            (rtmul (StarAlgCorrespondence.identity b.carrier) f b' x))) =
      relTensorMapLM (StarAlgCorrespondenceHom.id g) (relTensor_lid f).toHom
        (rtmul g (relTensor (StarAlgCorrespondence.identity b.carrier) f) y
          (rtmul (StarAlgCorrespondence.identity b.carrier) f b' x))
    rw [assocInvLM_rtmul, relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply,
      relTensor_rid_rtmul, relTensorMapLM_rtmul, StarAlgCorrespondenceHom.id_apply,
      relTensor_lid_rtmul]
    exact rtmul_balanced g f y b' x

end BicategoryInstance

/-! =========================================================================
    4. Connes Fusion of Hilbert Correspondences (`SeparationQuotient` + `Completion`)
    ========================================================================= -/

section ConnesFusion

/-- A Connes fusion inner-product package on the algebraic tensor product `C₁.H ⊗[ℂ] C₂.H`
induced by a faithful normal state/weight or operator-valued inner product on the middle algebra `B`:
bundles a `B`-balanced positive-semidefinite sesquilinear form (conjugate-linear in the left
argument, linear in the right argument, matching Mathlib's `InnerProductSpace` convention) together
with `*`-adjointness and boundedness for the outer `A` and `C` actions. -/
def ConnesFusionPackage
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    [Ring C] [Algebra ℂ C] [StarRing C]
    (C₁ : HilbertCorrespondence.{u₁, u₂, v} A B)
    (C₂ : HilbertCorrespondence.{u₂, u₃, w} B C) : Type (max v w) :=
  { sesq : (C₁.H ⊗[ℂ] C₂.H) →ₗ⋆[ℂ] (C₁.H ⊗[ℂ] C₂.H) →ₗ[ℂ] ℂ //
    (∀ u v : C₁.H ⊗[ℂ] C₂.H, starRingEnd ℂ (sesq v u) = sesq u v) ∧
    (∀ u : C₁.H ⊗[ℂ] C₂.H, 0 ≤ Complex.re (sesq u u)) ∧
    (∀ (x₁ : C₁.H) (b : B) (y₁ : C₂.H) (v : C₁.H ⊗[ℂ] C₂.H),
      sesq (C₁.rAct x₁ b ⊗ₜ[ℂ] y₁) v = sesq (x₁ ⊗ₜ[ℂ] C₂.lAct b y₁) v) ∧
    (∀ (a : A) (u v : C₁.H ⊗[ℂ] C₂.H),
      sesq (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u) v =
        sesq u (TensorProduct.map (C₁.leftRep (star a)).toLinearMap LinearMap.id v)) ∧
    (∀ (a : A) (u : C₁.H ⊗[ℂ] C₂.H),
      Complex.re (sesq (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u)
        (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u)) ≤
        ‖C₁.leftRep a‖ ^ 2 * Complex.re (sesq u u)) ∧
    (∀ (c : C) (u v : C₁.H ⊗[ℂ] C₂.H),
      sesq (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u) v =
        sesq u (TensorProduct.map LinearMap.id
          (C₂.rightRep (MulOpposite.op (star c))).toLinearMap v)) ∧
    (∀ (c : C) (u : C₁.H ⊗[ℂ] C₂.H),
      Complex.re (sesq (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u)
        (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u)) ≤
        ‖C₂.rightRep (MulOpposite.op c)‖ ^ 2 * Complex.re (sesq u u)) }

namespace ConnesFusionPackage

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]
  [Ring C] [Algebra ℂ C] [StarRing C]
  {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
  {C₂ : HilbertCorrespondence.{u₂, u₃, w} B C}

@[reducible] def mk
    (sesq : (C₁.H ⊗[ℂ] C₂.H) →ₗ⋆[ℂ] (C₁.H ⊗[ℂ] C₂.H) →ₗ[ℂ] ℂ)
    (hermitian : ∀ u v : C₁.H ⊗[ℂ] C₂.H, starRingEnd ℂ (sesq v u) = sesq u v)
    (pos_semidef : ∀ u : C₁.H ⊗[ℂ] C₂.H, 0 ≤ Complex.re (sesq u u))
    (balanced : ∀ (x₁ : C₁.H) (b : B) (y₁ : C₂.H) (v : C₁.H ⊗[ℂ] C₂.H),
      sesq (C₁.rAct x₁ b ⊗ₜ[ℂ] y₁) v = sesq (x₁ ⊗ₜ[ℂ] C₂.lAct b y₁) v)
    (left_adj : ∀ (a : A) (u v : C₁.H ⊗[ℂ] C₂.H),
      sesq (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u) v =
        sesq u (TensorProduct.map (C₁.leftRep (star a)).toLinearMap LinearMap.id v))
    (left_norm_bound : ∀ (a : A) (u : C₁.H ⊗[ℂ] C₂.H),
      Complex.re (sesq (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u)
        (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u)) ≤
        ‖C₁.leftRep a‖ ^ 2 * Complex.re (sesq u u))
    (right_adj : ∀ (c : C) (u v : C₁.H ⊗[ℂ] C₂.H),
      sesq (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u) v =
        sesq u (TensorProduct.map LinearMap.id
          (C₂.rightRep (MulOpposite.op (star c))).toLinearMap v))
    (right_norm_bound : ∀ (c : C) (u : C₁.H ⊗[ℂ] C₂.H),
      Complex.re (sesq (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u)
        (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u)) ≤
        ‖C₂.rightRep (MulOpposite.op c)‖ ^ 2 * Complex.re (sesq u u)) :
    ConnesFusionPackage C₁ C₂ :=
  ⟨sesq, hermitian, pos_semidef, balanced, left_adj, left_norm_bound, right_adj, right_norm_bound⟩

@[reducible] def sesq (P : ConnesFusionPackage C₁ C₂) :
    (C₁.H ⊗[ℂ] C₂.H) →ₗ⋆[ℂ] (C₁.H ⊗[ℂ] C₂.H) →ₗ[ℂ] ℂ :=
  P.1

theorem hermitian (P : ConnesFusionPackage C₁ C₂) (u v : C₁.H ⊗[ℂ] C₂.H) :
    starRingEnd ℂ (P.sesq v u) = P.sesq u v :=
  P.2.1 u v

theorem pos_semidef (P : ConnesFusionPackage C₁ C₂) (u : C₁.H ⊗[ℂ] C₂.H) :
    0 ≤ Complex.re (P.sesq u u) :=
  P.2.2.1 u

theorem balanced (P : ConnesFusionPackage C₁ C₂)
    (x₁ : C₁.H) (b : B) (y₁ : C₂.H) (v : C₁.H ⊗[ℂ] C₂.H) :
    P.sesq (C₁.rAct x₁ b ⊗ₜ[ℂ] y₁) v = P.sesq (x₁ ⊗ₜ[ℂ] C₂.lAct b y₁) v :=
  P.2.2.2.1 x₁ b y₁ v

theorem left_adj (P : ConnesFusionPackage C₁ C₂) (a : A) (u v : C₁.H ⊗[ℂ] C₂.H) :
    P.sesq (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u) v =
      P.sesq u (TensorProduct.map (C₁.leftRep (star a)).toLinearMap LinearMap.id v) :=
  P.2.2.2.2.1 a u v

theorem left_norm_bound (P : ConnesFusionPackage C₁ C₂) (a : A) (u : C₁.H ⊗[ℂ] C₂.H) :
    Complex.re (P.sesq (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u)
      (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u)) ≤
      ‖C₁.leftRep a‖ ^ 2 * Complex.re (P.sesq u u) :=
  P.2.2.2.2.2.1 a u

theorem right_adj (P : ConnesFusionPackage C₁ C₂) (c : C) (u v : C₁.H ⊗[ℂ] C₂.H) :
    P.sesq (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u) v =
      P.sesq u (TensorProduct.map LinearMap.id
        (C₂.rightRep (MulOpposite.op (star c))).toLinearMap v) :=
  P.2.2.2.2.2.2.1 c u v

theorem right_norm_bound (P : ConnesFusionPackage C₁ C₂) (c : C) (u : C₁.H ⊗[ℂ] C₂.H) :
    Complex.re (P.sesq (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u)
      (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u)) ≤
      ‖C₂.rightRep (MulOpposite.op c)‖ ^ 2 * Complex.re (P.sesq u u) :=
  P.2.2.2.2.2.2.2 c u

end ConnesFusionPackage

theorem ConnesFusionPackage.balanced_right
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    [Ring C] [Algebra ℂ C] [StarRing C]
    {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₂, u₃, w} B C}
    (P : ConnesFusionPackage C₁ C₂)
    (u : C₁.H ⊗[ℂ] C₂.H) (x₂ : C₁.H) (b : B) (y₂ : C₂.H) :
    P.sesq u (C₁.rAct x₂ b ⊗ₜ[ℂ] y₂) = P.sesq u (x₂ ⊗ₜ[ℂ] C₂.lAct b y₂) := by
  have h := P.balanced x₂ b y₂ u
  have hc := congrArg (starRingEnd ℂ) h
  simpa [P.hermitian] using hc

/-- Dedicated pre-Hilbert type synonym over `C₁.H ⊗[ℂ] C₂.H` parametrized by a
`ConnesFusionPackage`, preventing any `TensorProduct.instInner` typeclass diamonds. -/
def ConnesFusionPre
    {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    [Ring C] [Algebra ℂ C] [StarRing C]
    {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
    {C₂ : HilbertCorrespondence.{u₂, u₃, w} B C}
    (P : ConnesFusionPackage C₁ C₂) : Type (max v w) :=
  { _val : C₁.H ⊗[ℂ] C₂.H // P = P }

namespace ConnesFusionPre

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]
  [Ring C] [Algebra ℂ C] [StarRing C]
  {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
  {C₂ : HilbertCorrespondence.{u₂, u₃, w} B C}
  {P : ConnesFusionPackage C₁ C₂}

def mk (toTensor : C₁.H ⊗[ℂ] C₂.H) : ConnesFusionPre P := ⟨toTensor, rfl⟩

def toTensor (x : ConnesFusionPre P) : C₁.H ⊗[ℂ] C₂.H := x.1

@[simp] theorem toTensor_mk (t : C₁.H ⊗[ℂ] C₂.H) :
    (ConnesFusionPre.mk (P := P) t).toTensor = t := rfl

@[ext] theorem ext {x y : ConnesFusionPre P} (h : x.toTensor = y.toTensor) : x = y :=
  Subtype.ext h

section LocalCore

private local instance instAddCommGroupLocal : AddCommGroup (ConnesFusionPre P) where
  add x y := ConnesFusionPre.mk (x.toTensor + y.toTensor)
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ConnesFusionPre.mk 0
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ConnesFusionPre.mk (n • x.toTensor)
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg x := ConnesFusionPre.mk (-x.toTensor)
  zsmul n x := ConnesFusionPre.mk (n • x.toTensor)
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

private local instance instModuleLocal : Module ℂ (ConnesFusionPre P) where
  smul c x := ConnesFusionPre.mk (c • x.toTensor)
  one_smul x := by ext; exact one_smul ℂ _
  mul_smul c₁ c₂ x := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c x y := by ext; exact smul_add _ _ _
  add_smul c₁ c₂ x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul ℂ _

private local instance instPreInnerProductSpaceCore :
    PreInnerProductSpace.Core ℂ (ConnesFusionPre P) where
  inner x y := P.sesq x.toTensor y.toTensor
  conj_inner_symm x y := P.hermitian x.toTensor y.toTensor
  re_inner_nonneg x := P.pos_semidef x.toTensor
  add_left x y z := by
    change P.sesq (x.toTensor + y.toTensor) z.toTensor =
      P.sesq x.toTensor z.toTensor + P.sesq y.toTensor z.toTensor
    simp
  smul_left x y r := by
    change P.sesq (r • x.toTensor) y.toTensor = starRingEnd ℂ r * P.sesq x.toTensor y.toTensor
    simp

instance instSeminormedAddCommGroup : SeminormedAddCommGroup (ConnesFusionPre P) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance instNormedSpace : NormedSpace ℂ (ConnesFusionPre P) :=
  InnerProductSpace.Core.toNormedSpace (𝕜 := ℂ)

instance instInnerProductSpace : InnerProductSpace ℂ (ConnesFusionPre P) :=
  InnerProductSpace.ofCore instPreInnerProductSpaceCore

end LocalCore

@[simp] theorem toTensor_zero : (0 : ConnesFusionPre P).toTensor = 0 := rfl
@[simp] theorem toTensor_add (x y : ConnesFusionPre P) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl
@[simp] theorem toTensor_neg (x : ConnesFusionPre P) : (-x).toTensor = -x.toTensor := rfl
@[simp] theorem toTensor_sub (x y : ConnesFusionPre P) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl
@[simp] theorem toTensor_smul (c : ℂ) (x : ConnesFusionPre P) :
    (c • x).toTensor = c • x.toTensor := rfl

theorem inner_def (x y : ConnesFusionPre P) :
    ⟪x, y⟫_ℂ = P.sesq x.toTensor y.toTensor :=
  rfl

theorem norm_sq_eq (x : ConnesFusionPre P) :
    ‖x‖ ^ 2 = Complex.re (P.sesq x.toTensor x.toTensor) :=
  norm_sq_eq_re_inner (𝕜 := ℂ) x

end ConnesFusionPre

section ConnesFusionConstruction

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
  [Ring A] [Algebra ℂ A] [StarRing A]
  [Ring B] [Algebra ℂ B] [StarRing B]
  [Ring C] [Algebra ℂ C] [StarRing C]
  {C₁ : HilbertCorrespondence.{u₁, u₂, v} A B}
  {C₂ : HilbertCorrespondence.{u₂, u₃, w} B C}

private def connesPreLeftLM (P : ConnesFusionPackage C₁ C₂) (a : A) :
    ConnesFusionPre P →ₗ[ℂ] ConnesFusionPre P where
  toFun x := ConnesFusionPre.mk (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id x.toTensor)
  map_add' x y := by ext; simp [map_add]
  map_smul' s x := by ext; simp [map_smul]

private def connesPreRightLM (P : ConnesFusionPackage C₁ C₂) (c : C) :
    ConnesFusionPre P →ₗ[ℂ] ConnesFusionPre P where
  toFun x := ConnesFusionPre.mk (TensorProduct.map LinearMap.id
    (C₂.rightRep (MulOpposite.op c)).toLinearMap x.toTensor)
  map_add' x y := by ext; simp [map_add]
  map_smul' s x := by ext; simp [map_smul]

private def connesPreLeftCLM (P : ConnesFusionPackage C₁ C₂) (a : A) :
    ConnesFusionPre P →L[ℂ] ConnesFusionPre P :=
  (connesPreLeftLM P a).mkContinuous ‖C₁.leftRep a‖ fun x => by
    have hsq : ‖connesPreLeftLM P a x‖ ^ 2 ≤ (‖C₁.leftRep a‖ * ‖x‖) ^ 2 := by
      rw [ConnesFusionPre.norm_sq_eq, mul_pow, ConnesFusionPre.norm_sq_eq]
      exact P.left_norm_bound a x.toTensor
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)) <| by
      simpa [sq] using hsq

private def connesPreRightCLM (P : ConnesFusionPackage C₁ C₂) (c : C) :
    ConnesFusionPre P →L[ℂ] ConnesFusionPre P :=
  (connesPreRightLM P c).mkContinuous ‖C₂.rightRep (MulOpposite.op c)‖ fun x => by
    have hsq : ‖connesPreRightLM P c x‖ ^ 2 ≤
        (‖C₂.rightRep (MulOpposite.op c)‖ * ‖x‖) ^ 2 := by
      rw [ConnesFusionPre.norm_sq_eq, mul_pow, ConnesFusionPre.norm_sq_eq]
      exact P.right_norm_bound c x.toTensor
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)) <| by
      simpa [sq] using hsq

private def connesQuotLeftCLM (P : ConnesFusionPackage C₁ C₂) (a : A) :
    SeparationQuotient (ConnesFusionPre P) →L[ℂ] SeparationQuotient (ConnesFusionPre P) :=
  SeparationQuotient.liftCLM ((SeparationQuotient.mkCLM ℂ (ConnesFusionPre P)).comp
    (connesPreLeftCLM P a)) fun x y hxy => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        SeparationQuotient.mkCLM_apply, SeparationQuotient.mkCLM_apply]
      rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm, ← map_sub]
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      have hbd := (connesPreLeftCLM P a).le_opNorm (x - y)
      rw [hxy, mul_zero] at hbd
      exact le_antisymm hbd (norm_nonneg _)

private def connesQuotRightCLM (P : ConnesFusionPackage C₁ C₂) (c : C) :
    SeparationQuotient (ConnesFusionPre P) →L[ℂ] SeparationQuotient (ConnesFusionPre P) :=
  SeparationQuotient.liftCLM ((SeparationQuotient.mkCLM ℂ (ConnesFusionPre P)).comp
    (connesPreRightCLM P c)) fun x y hxy => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        SeparationQuotient.mkCLM_apply, SeparationQuotient.mkCLM_apply]
      rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm, ← map_sub]
      rw [Metric.inseparable_iff, dist_eq_norm] at hxy
      have hbd := (connesPreRightCLM P c).le_opNorm (x - y)
      rw [hxy, mul_zero] at hbd
      exact le_antisymm hbd (norm_nonneg _)

private def connesComplLeftCLM (P : ConnesFusionPackage C₁ C₂) (a : A) :
    UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)) →L[ℂ]
      UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)) :=
  (connesQuotLeftCLM P a).completion

private def connesComplRightCLM (P : ConnesFusionPackage C₁ C₂) (c : C) :
    UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)) →L[ℂ]
      UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)) :=
  (connesQuotRightCLM P c).completion

@[simp]
private theorem connesComplLeftCLM_coe (P : ConnesFusionPackage C₁ C₂) (a : A)
    (x : ConnesFusionPre P) :
    connesComplLeftCLM P a (SeparationQuotient.mk x : SeparationQuotient (ConnesFusionPre P)) =
      ((SeparationQuotient.mk (connesPreLeftCLM P a x) :
        SeparationQuotient (ConnesFusionPre P)) :
          UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P))) := by
  simp [connesComplLeftCLM, connesQuotLeftCLM]

@[simp]
private theorem connesComplRightCLM_coe (P : ConnesFusionPackage C₁ C₂) (c : C)
    (x : ConnesFusionPre P) :
    connesComplRightCLM P c (SeparationQuotient.mk x : SeparationQuotient (ConnesFusionPre P)) =
      ((SeparationQuotient.mk (connesPreRightCLM P c x) :
        SeparationQuotient (ConnesFusionPre P)) :
          UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P))) := by
  simp [connesComplRightCLM, connesQuotRightCLM]

private theorem connesCompl_ext
    (P : ConnesFusionPackage C₁ C₂)
    {T₁ T₂ : UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)) →L[ℂ]
      UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P))}
    (h : ∀ x : ConnesFusionPre P,
      T₁ (SeparationQuotient.mk x : SeparationQuotient (ConnesFusionPre P)) =
        T₂ (SeparationQuotient.mk x : SeparationQuotient (ConnesFusionPre P))) :
    T₁ = T₂ := by
  ext z
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih q =>
    rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
    exact h x

/-- **Connes fusion** `C₁ ⊠_P C₂` of two Hilbert correspondences: the `SeparationQuotient`
and `UniformSpace.Completion` of `ConnesFusionPre P`, carrying continuous unital `*`-representations
of `A` (left) and `Cᵐᵒᵖ` (right) that commute. -/
def connesFusion (P : ConnesFusionPackage C₁ C₂) :
    HilbertCorrespondence.{u₁, u₃, max v w} A C :=
  HilbertCorrespondence.mk
    (UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))
    { toFun := connesComplLeftCLM P
      map_one' := by
        apply connesCompl_ext P; intro x
        change connesComplLeftCLM P 1 (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
          UniformSpace.Completion.coe' (SeparationQuotient.mk x)
        rw [connesComplLeftCLM_coe]
        congr 2; ext
        change TensorProduct.map (C₁.leftRep 1).toLinearMap LinearMap.id x.toTensor = x.toTensor
        induction x.toTensor using TensorProduct.inductionOn with
        | tmul x₁ x₂ => simp
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      map_mul' := fun a₁ a₂ => by
        apply connesCompl_ext P; intro x
        change connesComplLeftCLM P (a₁ * a₂)
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
          connesComplLeftCLM P a₁ (connesComplLeftCLM P a₂
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x)))
        rw [connesComplLeftCLM_coe, connesComplLeftCLM_coe, connesComplLeftCLM_coe]
        congr 2; ext
        change TensorProduct.map (C₁.leftRep (a₁ * a₂)).toLinearMap LinearMap.id x.toTensor =
          TensorProduct.map (C₁.leftRep a₁).toLinearMap LinearMap.id
            (TensorProduct.map (C₁.leftRep a₂).toLinearMap LinearMap.id x.toTensor)
        induction x.toTensor using TensorProduct.inductionOn with
        | tmul x₁ x₂ => simp [map_mul]
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      map_zero' := by
        apply connesCompl_ext P; intro x
        change connesComplLeftCLM P 0 (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) = 0
        rw [connesComplLeftCLM_coe]
        have hz : connesPreLeftCLM P 0 x = 0 := by
          ext; simp [connesPreLeftCLM, connesPreLeftLM]
        rw [hz]
        simp
      map_add' := fun a₁ a₂ => by
        apply connesCompl_ext P; intro x
        change connesComplLeftCLM P (a₁ + a₂)
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
          connesComplLeftCLM P a₁ (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) +
          connesComplLeftCLM P a₂ (UniformSpace.Completion.coe' (SeparationQuotient.mk x))
        rw [connesComplLeftCLM_coe, connesComplLeftCLM_coe, connesComplLeftCLM_coe]
        have ha : connesPreLeftCLM P (a₁ + a₂) x =
            connesPreLeftCLM P a₁ x + connesPreLeftCLM P a₂ x := by
          ext; simp [connesPreLeftCLM, connesPreLeftLM, TensorProduct.map_add_left]
        rw [ha, SeparationQuotient.mk_add]
        exact UniformSpace.Completion.coe_add _ _
      commutes' := fun s => by
        apply connesCompl_ext P; intro x
        rw [connesComplLeftCLM_coe, Algebra.algebraMap_eq_smul_one]
        have hs : connesPreLeftCLM P (s • (1 : A)) x = s • x := by
          ext
          change TensorProduct.map (C₁.leftRep (s • (1 : A))).toLinearMap LinearMap.id
            x.toTensor = s • x.toTensor
          induction x.toTensor using TensorProduct.inductionOn with
          | tmul x₁ x₂ =>
            rw [map_smul, map_one]
            exact (TensorProduct.mk ℂ C₁.H C₂.H).map_smul₂ s x₁ x₂
          | add u₁ u₂ hu₁ hu₂ => simp only [map_add, smul_add, hu₁, hu₂]
        rw [hs, SeparationQuotient.mk_smul]
        exact UniformSpace.Completion.coe_smul s _
      map_star' := fun a => by
        apply ContinuousLinearMap.ext; intro η
        apply ext_inner_left ℂ; intro ξ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        induction ξ, η using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (continuous_inner.comp₂ continuous_fst ((connesComplLeftCLM P (star a)).continuous.comp continuous_snd))
            (continuous_inner.comp₂ ((connesComplLeftCLM P a).continuous.comp continuous_fst) continuous_snd)
        | ih q₁ q₂ =>
          rcases SeparationQuotient.surjective_mk q₁ with ⟨x₁, rfl⟩
          rcases SeparationQuotient.surjective_mk q₂ with ⟨x₂, rfl⟩
          rw [connesComplLeftCLM_coe, connesComplLeftCLM_coe]
          simp only [UniformSpace.Completion.inner_coe]
          change ⟪x₁, connesPreLeftCLM P (star a) x₂⟫_ℂ = ⟪connesPreLeftCLM P a x₁, x₂⟫_ℂ
          simpa [ConnesFusionPre.inner_def, connesPreLeftCLM, connesPreLeftLM] using
            (P.left_adj a x₁.toTensor x₂.toTensor).symm }
    { toFun := fun c => connesComplRightCLM P c.unop
      map_one' := by
        apply connesCompl_ext P; intro x
        rw [MulOpposite.unop_one]
        change connesComplRightCLM P 1 (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
          UniformSpace.Completion.coe' (SeparationQuotient.mk x)
        rw [connesComplRightCLM_coe]
        congr 2; ext
        change TensorProduct.map LinearMap.id
          (C₂.rightRep (MulOpposite.op (1 : C))).toLinearMap x.toTensor = x.toTensor
        induction x.toTensor using TensorProduct.inductionOn with
        | tmul x₁ x₂ => simp
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      map_mul' := fun c₁ c₂ => by
        apply connesCompl_ext P; intro x
        rw [MulOpposite.unop_mul]
        change connesComplRightCLM P (c₂.unop * c₁.unop)
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
          connesComplRightCLM P c₁.unop (connesComplRightCLM P c₂.unop
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x)))
        rw [connesComplRightCLM_coe, connesComplRightCLM_coe, connesComplRightCLM_coe]
        congr 2; ext
        change TensorProduct.map LinearMap.id
          (C₂.rightRep (MulOpposite.op (c₂.unop * c₁.unop))).toLinearMap x.toTensor =
          TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c₁.unop)).toLinearMap
            (TensorProduct.map LinearMap.id
              (C₂.rightRep (MulOpposite.op c₂.unop)).toLinearMap x.toTensor)
        induction x.toTensor using TensorProduct.inductionOn with
        | tmul x₁ x₂ => simp [MulOpposite.op_mul, map_mul]
        | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]
      map_zero' := by
        apply connesCompl_ext P; intro x
        rw [MulOpposite.unop_zero]
        change connesComplRightCLM P 0 (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) = 0
        rw [connesComplRightCLM_coe]
        have hz : connesPreRightCLM P 0 x = 0 := by
          ext; simp [connesPreRightCLM, connesPreRightLM]
        rw [hz]
        simp
      map_add' := fun c₁ c₂ => by
        apply connesCompl_ext P; intro x
        rw [MulOpposite.unop_add]
        change connesComplRightCLM P (c₁.unop + c₂.unop)
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
          connesComplRightCLM P c₁.unop (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) +
          connesComplRightCLM P c₂.unop (UniformSpace.Completion.coe' (SeparationQuotient.mk x))
        rw [connesComplRightCLM_coe, connesComplRightCLM_coe, connesComplRightCLM_coe]
        have ha : connesPreRightCLM P (c₁.unop + c₂.unop) x =
            connesPreRightCLM P c₁.unop x + connesPreRightCLM P c₂.unop x := by
          ext; simp [connesPreRightCLM, connesPreRightLM, TensorProduct.map_add_right]
        rw [ha, SeparationQuotient.mk_add]
        exact UniformSpace.Completion.coe_add _ _
      commutes' := fun s => by
        apply connesCompl_ext P; intro x
        rw [Algebra.algebraMap_eq_smul_one, MulOpposite.unop_smul, MulOpposite.unop_one,
          connesComplRightCLM_coe]
        have hs : connesPreRightCLM P (s • (1 : C)) x = s • x := by
          ext
          change TensorProduct.map LinearMap.id
            (C₂.rightRep (MulOpposite.op (s • (1 : C)))).toLinearMap x.toTensor = s • x.toTensor
          induction x.toTensor using TensorProduct.inductionOn with
          | tmul x₁ x₂ => simp [MulOpposite.op_smul, TensorProduct.tmul_smul]
          | add u₁ u₂ hu₁ hu₂ => simp only [map_add, smul_add, hu₁, hu₂]
        rw [hs, SeparationQuotient.mk_smul]
        exact UniformSpace.Completion.coe_smul s _
      map_star' := fun c => by
        apply ContinuousLinearMap.ext; intro η
        apply ext_inner_left ℂ; intro ξ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        induction ξ, η using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (continuous_inner.comp₂ continuous_fst
              ((connesComplRightCLM P (star c).unop).continuous.comp continuous_snd))
            (continuous_inner.comp₂ ((connesComplRightCLM P c.unop).continuous.comp continuous_fst)
              continuous_snd)
        | ih q₁ q₂ =>
          rcases SeparationQuotient.surjective_mk q₁ with ⟨x₁, rfl⟩
          rcases SeparationQuotient.surjective_mk q₂ with ⟨x₂, rfl⟩
          rw [MulOpposite.unop_star, connesComplRightCLM_coe, connesComplRightCLM_coe]
          simp only [UniformSpace.Completion.inner_coe]
          change ⟪x₁, connesPreRightCLM P (star c.unop) x₂⟫_ℂ =
            ⟪connesPreRightCLM P c.unop x₁, x₂⟫_ℂ
          simpa [ConnesFusionPre.inner_def, connesPreRightCLM, connesPreRightLM] using
            (P.right_adj c.unop x₁.toTensor x₂.toTensor).symm }
    (fun a c => by
      rw [Commute, SemiconjBy]
      apply connesCompl_ext P; intro x
      change connesComplLeftCLM P a (connesComplRightCLM P (MulOpposite.op c).unop
          (UniformSpace.Completion.coe' (SeparationQuotient.mk x))) =
        connesComplRightCLM P (MulOpposite.op c).unop (connesComplLeftCLM P a
          (UniformSpace.Completion.coe' (SeparationQuotient.mk x)))
      rw [MulOpposite.unop_op, connesComplRightCLM_coe, connesComplLeftCLM_coe,
        connesComplLeftCLM_coe, connesComplRightCLM_coe]
      congr 2; ext
      change TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id
          (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap x.toTensor) =
        TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap
          (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id x.toTensor)
      induction x.toTensor using TensorProduct.inductionOn with
      | tmul x₁ x₂ => simp
      | add u₁ u₂ hu₁ hu₂ => simp only [map_add, hu₁, hu₂])

/-- Canonical pure-tensor image `x ⊠_B y` in `(connesFusion P).H`. -/
def connesTensor (P : ConnesFusionPackage C₁ C₂) (x : C₁.H) (y : C₂.H) :
    (connesFusion P).H :=
  (UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk (x ⊗ₜ[ℂ] y))) :
    UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))

@[simp]
theorem connesTensor_inner (P : ConnesFusionPackage C₁ C₂)
    (x₁ x₂ : C₁.H) (y₁ y₂ : C₂.H) :
    ⟪connesTensor P x₁ y₁, connesTensor P x₂ y₂⟫_ℂ =
      P.sesq (x₁ ⊗ₜ[ℂ] y₁) (x₂ ⊗ₜ[ℂ] y₂) := by
  change ⟪(UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk (x₁ ⊗ₜ[ℂ] y₁))) :
      UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P))),
    (UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk (x₂ ⊗ₜ[ℂ] y₂))) :
      UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))⟫_ℂ =
    P.sesq (x₁ ⊗ₜ[ℂ] y₁) (x₂ ⊗ₜ[ℂ] y₂)
  rw [UniformSpace.Completion.inner_coe]
  rfl

@[simp]
theorem connesFusion_lAct_tensor (P : ConnesFusionPackage C₁ C₂)
    (a : A) (x : C₁.H) (y : C₂.H) :
    (connesFusion P).lAct a (connesTensor P x y) = connesTensor P (C₁.lAct a x) y := by
  change connesComplLeftCLM P a (connesTensor P x y) = connesTensor P (C₁.lAct a x) y
  unfold connesTensor
  rw [connesComplLeftCLM_coe]
  rfl

@[simp]
theorem connesFusion_rAct_tensor (P : ConnesFusionPackage C₁ C₂)
    (x : C₁.H) (y : C₂.H) (c : C) :
    (connesFusion P).rAct (connesTensor P x y) c = connesTensor P x (C₂.rAct y c) := by
  change connesComplRightCLM P (MulOpposite.op c).unop (connesTensor P x y) =
    connesTensor P x (C₂.rAct y c)
  unfold connesTensor
  rw [MulOpposite.unop_op, connesComplRightCLM_coe]
  rfl

/-- `B`-balancing in the completed Connes fusion Hilbert space:
`(x · b) ⊠_B y = x ⊠_B (b · y)`. -/
theorem connesFusion_balanced (P : ConnesFusionPackage C₁ C₂)
    (x : C₁.H) (b : B) (y : C₂.H) :
    connesTensor P (C₁.rAct x b) y = connesTensor P x (C₂.lAct b y) := by
  unfold connesTensor
  congr 1
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  rw [← sq_eq_zero_iff, ConnesFusionPre.norm_sq_eq]
  have hdiff : (ConnesFusionPre.mk (C₁.rAct x b ⊗ₜ[ℂ] y) -
      ConnesFusionPre.mk (x ⊗ₜ[ℂ] C₂.lAct b y) : ConnesFusionPre P).toTensor =
      C₁.rAct x b ⊗ₜ[ℂ] y - x ⊗ₜ[ℂ] C₂.lAct b y := rfl
  rw [hdiff]
  simp only [map_sub, LinearMap.sub_apply]
  have h1 := P.balanced x b y (C₁.rAct x b ⊗ₜ[ℂ] y)
  have h2 := P.balanced x b y (x ⊗ₜ[ℂ] C₂.lAct b y)
  have h3 := P.balanced_right (x ⊗ₜ[ℂ] C₂.lAct b y) x b y
  rw [h1, h2, h3]
  simp

private def connesFusionPreIso
    (P₁ P₂ : ConnesFusionPackage C₁ C₂)
    (W : (C₁.H ⊗[ℂ] C₂.H) →ₗ[ℂ] (C₁.H ⊗[ℂ] C₂.H))
    (hinner : ∀ u v : C₁.H ⊗[ℂ] C₂.H, P₂.sesq (W u) (W v) = P₁.sesq u v) :
    ConnesFusionPre P₁ →ₗᵢ[ℂ] SeparationQuotient (ConnesFusionPre P₂) :=
  { toFun := fun x => SeparationQuotient.mk (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂)
    map_add' := fun x y => by
      change SeparationQuotient.mk (ConnesFusionPre.mk (W (x.toTensor + y.toTensor)) :
          ConnesFusionPre P₂) =
        SeparationQuotient.mk (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂) +
          SeparationQuotient.mk (ConnesFusionPre.mk (W y.toTensor) : ConnesFusionPre P₂)
      rw [map_add]; rfl
    map_smul' := fun s x => by
      have h1 : (s • x).toTensor = s • x.toTensor := ConnesFusionPre.toTensor_smul s x
      have h2 : W ((s • x).toTensor) = s • W x.toTensor := by
        rw [h1]
        exact W.map_smul s x.toTensor
      have h3 : (ConnesFusionPre.mk (W (s • x).toTensor) : ConnesFusionPre P₂) =
          s • (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂) := by
        apply ConnesFusionPre.ext
        rw [ConnesFusionPre.toTensor_mk, h2, ConnesFusionPre.toTensor_smul,
          ConnesFusionPre.toTensor_mk]
      change SeparationQuotient.mk (ConnesFusionPre.mk (W (s • x).toTensor) :
          ConnesFusionPre P₂) =
        s • SeparationQuotient.mk (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂)
      rw [h3]
      exact (SeparationQuotient.mk_smul s _).symm
    norm_map' := fun x => by
      have hsq : ‖(SeparationQuotient.mk (ConnesFusionPre.mk (W x.toTensor) :
          ConnesFusionPre P₂) : SeparationQuotient (ConnesFusionPre P₂))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
        change Complex.re (P₂.sesq (W x.toTensor) (W x.toTensor)) =
          Complex.re (P₁.sesq x.toTensor x.toTensor)
        rw [hinner]
      exact (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.le)).antisymm
        (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.ge)) }

private def connesFusionQIso
    (P₁ P₂ : ConnesFusionPackage C₁ C₂)
    (W : (C₁.H ⊗[ℂ] C₂.H) →ₗ[ℂ] (C₁.H ⊗[ℂ] C₂.H))
    (hinner : ∀ u v : C₁.H ⊗[ℂ] C₂.H, P₂.sesq (W u) (W v) = P₁.sesq u v) :
    SeparationQuotient (ConnesFusionPre P₁) →ₗᵢ[ℂ]
      SeparationQuotient (ConnesFusionPre P₂) :=
  let preIso := connesFusionPreIso P₁ P₂ W hinner
  { toLinearMap :=
      SeparationQuotient.liftCLM preIso.toContinuousLinearMap fun x y hxy => by
        change preIso x = preIso y
        rw [← sub_eq_zero, ← norm_eq_zero, ← map_sub, preIso.norm_map]
        rw [Metric.inseparable_iff, dist_eq_norm] at hxy
        exact hxy
    norm_map' := fun q => by
      rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
      exact preIso.norm_map x }

private theorem connesFusionQIso_mk
    (P₁ P₂ : ConnesFusionPackage C₁ C₂)
    (W : (C₁.H ⊗[ℂ] C₂.H) →ₗ[ℂ] (C₁.H ⊗[ℂ] C₂.H))
    (hinner : ∀ u v : C₁.H ⊗[ℂ] C₂.H, P₂.sesq (W u) (W v) = P₁.sesq u v)
    (x : ConnesFusionPre P₁) :
    connesFusionQIso P₁ P₂ W hinner (SeparationQuotient.mk x) =
      SeparationQuotient.mk (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂) :=
  rfl

/-- Any `A`-`C`-bilinear `ℂ`-linear equivalence on `C₁.H ⊗[ℂ] C₂.H` intertwining `P₁.sesq`
and `P₂.sesq` (e.g. Connes' Radon–Nikodym spatial derivative cocycle between two faithful
normal weights) induces a Hilbert-correspondence unitary `(connesFusion P₁) ≃ᵤ (connesFusion P₂)`. -/
def connesFusion_unitary_of_isometric_intertwiner
    (P₁ P₂ : ConnesFusionPackage C₁ C₂)
    (W : (C₁.H ⊗[ℂ] C₂.H) ≃ₗ[ℂ] (C₁.H ⊗[ℂ] C₂.H))
    (hinner : ∀ u v : C₁.H ⊗[ℂ] C₂.H, P₂.sesq (W u) (W v) = P₁.sesq u v)
    (hleft : ∀ (a : A) (u : C₁.H ⊗[ℂ] C₂.H),
      W (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u) =
        TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id (W u))
    (hright : ∀ (c : C) (u : C₁.H ⊗[ℂ] C₂.H),
      W (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap u) =
        TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op c)).toLinearMap (W u)) :
    HilbertCorrespondenceUnitary (connesFusion P₁) (connesFusion P₂) :=
  let hinnerInv : ∀ u v : C₁.H ⊗[ℂ] C₂.H,
      P₁.sesq (W.symm.toLinearMap u) (W.symm.toLinearMap v) = P₂.sesq u v := fun u v => by
    have hi := hinner (W.symm u) (W.symm v)
    rw [W.apply_symm_apply, W.apply_symm_apply] at hi
    exact hi.symm
  let qIso := connesFusionQIso P₁ P₂ W.toLinearMap hinner
  let qInvIso := connesFusionQIso P₂ P₁ W.symm.toLinearMap hinnerInv
  let U : UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P₁)) ≃ₗᵢ[ℂ]
      UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P₂)) :=
    LinearIsometryEquiv.ofLinearIsometry qIso.completion qInvIso.completion.toLinearMap
      (by
        ext z
        induction z using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (qIso.completion.toContinuousLinearMap.comp
            qInvIso.completion.toContinuousLinearMap).continuous continuous_id
        | ih q =>
          rcases SeparationQuotient.surjective_mk q with ⟨y, rfl⟩
          simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
            LinearIsometry.completion_apply_coe, LinearMap.id_apply]
          change UniformSpace.Completion.coe' (qIso (qInvIso (SeparationQuotient.mk y))) =
            UniformSpace.Completion.coe' (SeparationQuotient.mk y)
          rw [connesFusionQIso_mk, connesFusionQIso_mk]
          refine congrArg UniformSpace.Completion.coe' (congrArg SeparationQuotient.mk ?_)
          ext; simp [W.apply_symm_apply])
      (by
        ext z
        induction z using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (qInvIso.completion.toContinuousLinearMap.comp
            qIso.completion.toContinuousLinearMap).continuous continuous_id
        | ih q =>
          rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
          simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
            LinearIsometry.completion_apply_coe, LinearMap.id_apply]
          change UniformSpace.Completion.coe' (qInvIso (qIso (SeparationQuotient.mk x))) =
            UniformSpace.Completion.coe' (SeparationQuotient.mk x)
          rw [connesFusionQIso_mk, connesFusionQIso_mk]
          refine congrArg UniformSpace.Completion.coe' (congrArg SeparationQuotient.mk ?_)
          ext; simp [W.symm_apply_apply])
  HilbertCorrespondenceUnitary.mk U
    (fun a z => by
      let z' : UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P₁)) := z
      change U (connesComplLeftCLM P₁ a z') = connesComplLeftCLM P₂ a (U z')
      induction z' using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (U.continuous.comp (connesComplLeftCLM P₁ a).continuous)
          ((connesComplLeftCLM P₂ a).continuous.comp U.continuous)
      | ih q =>
        rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
        rw [connesComplLeftCLM_coe]
        have hU1 : U (UniformSpace.Completion.coe' (SeparationQuotient.mk (connesPreLeftCLM P₁ a x))) =
            UniformSpace.Completion.coe' (SeparationQuotient.mk
              (ConnesFusionPre.mk (W (connesPreLeftCLM P₁ a x).toTensor) : ConnesFusionPre P₂)) := by
          change qIso.completion (UniformSpace.Completion.coe'
              (SeparationQuotient.mk (connesPreLeftCLM P₁ a x))) = _
          rw [LinearIsometry.completion_apply_coe]
          exact congrArg UniformSpace.Completion.coe' (connesFusionQIso_mk P₁ P₂ W.toLinearMap hinner _)
        have hU2 : U (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
            UniformSpace.Completion.coe' (SeparationQuotient.mk
              (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂)) := by
          change qIso.completion (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) = _
          rw [LinearIsometry.completion_apply_coe]
          exact congrArg UniformSpace.Completion.coe' (connesFusionQIso_mk P₁ P₂ W.toLinearMap hinner _)
        rw [hU1, hU2, connesComplLeftCLM_coe]
        refine congrArg UniformSpace.Completion.coe' (congrArg SeparationQuotient.mk ?_)
        ext
        exact hleft a x.toTensor)
    (fun c z => by
      rcases c with ⟨c⟩
      let z' : UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P₁)) := z
      change U (connesComplRightCLM P₁ c z') = connesComplRightCLM P₂ c (U z')
      induction z' using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          (U.continuous.comp (connesComplRightCLM P₁ c).continuous)
          ((connesComplRightCLM P₂ c).continuous.comp U.continuous)
      | ih q =>
        rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
        rw [connesComplRightCLM_coe]
        have hU1 : U (UniformSpace.Completion.coe' (SeparationQuotient.mk (connesPreRightCLM P₁ c x))) =
            UniformSpace.Completion.coe' (SeparationQuotient.mk
              (ConnesFusionPre.mk (W (connesPreRightCLM P₁ c x).toTensor) : ConnesFusionPre P₂)) := by
          change qIso.completion (UniformSpace.Completion.coe'
              (SeparationQuotient.mk (connesPreRightCLM P₁ c x))) = _
          rw [LinearIsometry.completion_apply_coe]
          exact congrArg UniformSpace.Completion.coe' (connesFusionQIso_mk P₁ P₂ W.toLinearMap hinner _)
        have hU2 : U (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) =
            UniformSpace.Completion.coe' (SeparationQuotient.mk
              (ConnesFusionPre.mk (W x.toTensor) : ConnesFusionPre P₂)) := by
          change qIso.completion (UniformSpace.Completion.coe' (SeparationQuotient.mk x)) = _
          rw [LinearIsometry.completion_apply_coe]
          exact congrArg UniformSpace.Completion.coe' (connesFusionQIso_mk P₁ P₂ W.toLinearMap hinner _)
        rw [hU1, hU2, connesComplRightCLM_coe]
        refine congrArg UniformSpace.Completion.coe' (congrArg SeparationQuotient.mk ?_)
        ext
        exact hright c x.toTensor)

/-- Weight-independence corollary: any two `ConnesFusionPackage`s yielding the same
sesquilinear pairing (as in independent choices of faithful normal state/weight) have canonically
unitarily equivalent Connes fusion correspondences. -/
def connesFusion_unitary_of_equivalent_packages
    (P₁ P₂ : ConnesFusionPackage C₁ C₂)
    (hsesq : P₂.sesq = P₁.sesq) :
    HilbertCorrespondenceUnitary (connesFusion P₁) (connesFusion P₂) :=
  connesFusion_unitary_of_isometric_intertwiner P₁ P₂ (LinearEquiv.refl ℂ _)
    (fun u v => by simp [hsesq])
    (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- Helper lifting an isometric, `A`-`C`-bilinear map with dense image from a dense linear map
`ι : M →ₗ[ℂ] C₁.H` into `C₂.H` (with dense image) to a `HilbertCorrespondenceUnitary C₁ C₂`. -/
private def unitaryOfDenseIsometry
    {A : Type u₁} {C : Type u₃}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring C] [Algebra ℂ C] [StarRing C]
    {C₁ : HilbertCorrespondence.{u₁, u₃, v} A C}
    {C₂ : HilbertCorrespondence.{u₁, u₃, w} A C}
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ι₁ : M →ₗ[ℂ] C₁.H) (ι₂ : M →ₗ[ℂ] C₂.H)
    (hdense₁ : DenseRange ι₁) (hdense₂ : DenseRange ι₂)
    (hisom : ∀ m₁ m₂ : M, ⟪ι₂ m₁, ι₂ m₂⟫_ℂ = ⟪ι₁ m₁, ι₁ m₂⟫_ℂ)
    (hlact : ∀ (a : A) (m : M),
      ∃ m' : M, ι₁ m' = C₁.lAct a (ι₁ m) ∧ ι₂ m' = C₂.lAct a (ι₂ m))
    (hract : ∀ (c : C) (m : M),
      ∃ m' : M, ι₁ m' = C₁.rAct (ι₁ m) c ∧ ι₂ m' = C₂.rAct (ι₂ m) c) :
    HilbertCorrespondenceUnitary C₁ C₂ := by
  have hnorm : ∀ m : M, ‖ι₂ m‖ = ‖ι₁ m‖ := fun m => by
    have hsq : ‖ι₂ m‖ ^ 2 = ‖ι₁ m‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hisom m m]
    exact (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.le)).antisymm
      (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.ge))
  have hwd : ∀ {m₁ m₂ : M}, ι₁ m₁ = ι₁ m₂ → ι₂ m₁ = ι₂ m₂ := by
    intro m₁ m₂ h
    rw [← sub_eq_zero, ← norm_eq_zero, ← map_sub, hnorm (m₁ - m₂), map_sub, h, sub_self, norm_zero]
  let S₁ : Submodule ℂ C₁.H := LinearMap.range ι₁
  let U₀ : S₁ →ₗᵢ[ℂ] C₂.H :=
    { toFun := fun y => ι₂ (Classical.choose y.2)
      map_add' := fun y₁ y₂ => by
        have hy₁ : ι₁ (Classical.choose y₁.2) = y₁.1 := Classical.choose_spec y₁.2
        have hy₂ : ι₁ (Classical.choose y₂.2) = y₂.1 := Classical.choose_spec y₂.2
        have hy12 : ι₁ (Classical.choose (y₁ + y₂).2) = y₁.1 + y₂.1 :=
          Classical.choose_spec (y₁ + y₂).2
        have heq : ι₁ (Classical.choose (y₁ + y₂).2) =
            ι₁ (Classical.choose y₁.2 + Classical.choose y₂.2) := by
          rw [hy12, map_add, hy₁, hy₂]
        simpa [map_add] using hwd heq
      map_smul' := fun s y => by
        have hy : ι₁ (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        have hsy : ι₁ (Classical.choose (s • y).2) = s • y.1 :=
          Classical.choose_spec (s • y).2
        have heq : ι₁ (Classical.choose (s • y).2) = ι₁ (s • Classical.choose y.2) := by
          rw [hsy, map_smul, hy]
        simpa [map_smul] using hwd heq
      norm_map' := fun y => by
        have hy : ι₁ (Classical.choose y.2) = y.1 := Classical.choose_spec y.2
        simpa [hy] using hnorm (Classical.choose y.2) }
  have hU₀_apply : ∀ m : M, U₀ ⟨ι₁ m, ⟨m, rfl⟩⟩ = ι₂ m := fun m => by
    exact hwd (Classical.choose_spec (⟨m, rfl⟩ : ι₁ m ∈ S₁))
  have hS₁_dense : DenseRange S₁.subtypeL := by
    rw [DenseRange, Submodule.coe_subtypeL, Submodule.coe_subtype, Subtype.range_coe_subtype]
    exact hdense₁.mono (Set.range_subset_iff.mpr fun m => ⟨m, rfl⟩)
  let U_clm : C₁.H →L[ℂ] C₂.H :=
    U₀.toContinuousLinearMap.extend S₁.subtypeL
  have hU_ext : ∀ y : S₁, U_clm y.1 = U₀ y := fun y =>
    ContinuousLinearMap.extend_eq U₀.toContinuousLinearMap hS₁_dense
      isometry_subtype_coe.isUniformInducing y
  have hU_norm : ∀ x : C₁.H, ‖U_clm x‖ = ‖x‖ := fun x =>
    hS₁_dense.induction_on x
      (isClosed_eq U_clm.continuous.norm continuous_norm)
      (fun y => by
        change ‖U_clm y.1‖ = ‖y.1‖
        rw [hU_ext y]
        exact U₀.norm_map y)
  let U_iso : C₁.H →ₗᵢ[ℂ] C₂.H :=
    { toLinearMap := U_clm.toLinearMap
      norm_map' := hU_norm }
  have hU_apply_m : ∀ m : M, U_iso (ι₁ m) = ι₂ m := fun m => by
    change U_clm (ι₁ m) = ι₂ m
    have hm : ι₁ m ∈ S₁ := ⟨m, rfl⟩
    change U_clm (⟨ι₁ m, hm⟩ : S₁).1 = ι₂ m
    rw [hU_ext ⟨ι₁ m, hm⟩]
    exact hU₀_apply m
  have hU_dense : DenseRange U_iso := by
    refine hdense₂.mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨ι₁ m, hU_apply_m m⟩
  haveI : CompleteSpace C₁.H := C₁.complete
  have hU_closed : IsClosed (Set.range U_iso) :=
    U_iso.isometry.antilipschitzWith.isClosed_range U_iso.toContinuousLinearMap.uniformContinuous
  have hU_surj : Function.Surjective U_iso := by
    rw [← Set.range_eq_univ, ← hU_closed.closure_eq]
    exact hU_dense.closure_eq
  let U : C₁.H ≃ₗᵢ[ℂ] C₂.H := LinearIsometryEquiv.ofSurjective U_iso hU_surj
  have hU_eq_m : ∀ m : M, U (ι₁ m) = ι₂ m := hU_apply_m
  exact HilbertCorrespondenceUnitary.mk U
    (fun a x =>
      hdense₁.induction_on x
        (isClosed_eq
          (U.continuous.comp (C₁.leftRep a).continuous)
          ((C₂.leftRep a).continuous.comp U.continuous))
        (fun m => by
          obtain ⟨m', hm₁, hm₂⟩ := hlact a m
          change U (C₁.lAct a (ι₁ m)) = C₂.lAct a (U (ι₁ m))
          rw [← hm₁, hU_eq_m m', hU_eq_m m, hm₂]))
    (fun c x => by
      rcases c with ⟨c⟩
      exact hdense₁.induction_on x
        (isClosed_eq
          (U.continuous.comp (C₁.rightRep (MulOpposite.op c)).continuous)
          ((C₂.rightRep (MulOpposite.op c)).continuous.comp U.continuous))
        (fun m => by
          obtain ⟨m', hm₁, hm₂⟩ := hract c m
          change U (C₁.rAct (ι₁ m) c) = C₂.rAct (U (ι₁ m)) c
          rw [← hm₁, hU_eq_m m', hU_eq_m m, hm₂]))

private theorem connesPre_denseRange
    (P : ConnesFusionPackage C₁ C₂) :
    DenseRange (fun x : ConnesFusionPre P =>
      (UniformSpace.Completion.coe' (SeparationQuotient.mk x) : (connesFusion P).H)) := by
  have hq : Function.Surjective (SeparationQuotient.mk :
      ConnesFusionPre P → SeparationQuotient (ConnesFusionPre P)) :=
    SeparationQuotient.surjective_mk
  exact UniformSpace.Completion.denseRange_coe.comp hq.denseRange
    (UniformSpace.Completion.continuous_coe _)

private def connesPreMk (P : ConnesFusionPackage C₁ C₂) (u : C₁.H ⊗[ℂ] C₂.H) :
    (connesFusion P).H :=
  (UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk u)) :
    UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))

private theorem connesPreMk_tmul (P : ConnesFusionPackage C₁ C₂) (x : C₁.H) (y : C₂.H) :
    connesPreMk P (x ⊗ₜ[ℂ] y) = connesTensor P x y :=
  rfl

private theorem connesPreMk_add (P : ConnesFusionPackage C₁ C₂) (u₁ u₂ : C₁.H ⊗[ℂ] C₂.H) :
    connesPreMk P (u₁ + u₂) = connesPreMk P u₁ + connesPreMk P u₂ := by
  unfold connesPreMk
  change UniformSpace.Completion.coe' (SeparationQuotient.mk
      (ConnesFusionPre.mk u₁ + ConnesFusionPre.mk u₂)) =
    UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk u₁)) +
    UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk u₂))
  rw [SeparationQuotient.mk_add]
  exact UniformSpace.Completion.coe_add _ _

private theorem connesPreMk_smul (P : ConnesFusionPackage C₁ C₂) (s : ℂ) (u : C₁.H ⊗[ℂ] C₂.H) :
    connesPreMk P (s • u) = s • connesPreMk P u := by
  unfold connesPreMk
  change UniformSpace.Completion.coe' (SeparationQuotient.mk (s • ConnesFusionPre.mk u)) =
    s • UniformSpace.Completion.coe' (SeparationQuotient.mk (ConnesFusionPre.mk u))
  rw [SeparationQuotient.mk_smul]
  exact UniformSpace.Completion.coe_smul s _

private theorem connesTensor_add_left (P : ConnesFusionPackage C₁ C₂)
    (x₁ x₂ : C₁.H) (y : C₂.H) :
    connesTensor P (x₁ + x₂) y = connesTensor P x₁ y + connesTensor P x₂ y := by
  rw [← connesPreMk_tmul, TensorProduct.add_tmul, connesPreMk_add]; rfl

private theorem connesTensor_add_right (P : ConnesFusionPackage C₁ C₂)
    (x : C₁.H) (y₁ y₂ : C₂.H) :
    connesTensor P x (y₁ + y₂) = connesTensor P x y₁ + connesTensor P x y₂ := by
  rw [← connesPreMk_tmul, TensorProduct.tmul_add, connesPreMk_add]; rfl

private theorem connesTensor_smul_left (P : ConnesFusionPackage C₁ C₂)
    (s : ℂ) (x : C₁.H) (y : C₂.H) :
    connesTensor P (s • x) y = s • connesTensor P x y := by
  rw [← connesPreMk_tmul]
  have h : (s • x) ⊗ₜ[ℂ] y = s • (x ⊗ₜ[ℂ] y) :=
    (TensorProduct.mk ℂ C₁.H C₂.H).map_smul₂ s x y
  rw [h, connesPreMk_smul]; rfl

private theorem connesTensor_smul_right (P : ConnesFusionPackage C₁ C₂)
    (s : ℂ) (x : C₁.H) (y : C₂.H) :
    connesTensor P x (s • y) = s • connesTensor P x y := by
  rw [← connesPreMk_tmul, TensorProduct.tmul_smul, connesPreMk_smul]; rfl

/-- Left triple-tensor map `((C₁.H ⊗ C₂.H) ⊗ C₃.H) → (C₁ ⊠ C₂) ⊠ C₃`. -/
def connesTripleL
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃) :
    ((C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H) →ₗ[ℂ] (connesFusion P₁₂_₃).H :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun z => connesTensor P₁₂_₃ (connesPreMk P₁₂ u) z
          map_add' := fun z₁ z₂ => connesTensor_add_right P₁₂_₃ _ z₁ z₂
          map_smul' := fun s z => connesTensor_smul_right P₁₂_₃ s _ z }
      map_add' := fun u₁ u₂ => by
        ext z; dsimp
        rw [connesPreMk_add, connesTensor_add_left]
      map_smul' := fun s u => by
        ext z; dsimp
        rw [connesPreMk_smul, connesTensor_smul_left] }

/-- Right triple-tensor map `((C₁.H ⊗ C₂.H) ⊗ C₃.H) → C₁ ⊠ (C₂ ⊠ C₃)`. -/
def connesTripleR
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃)) :
    ((C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H) →ₗ[ℂ] (connesFusion P₁_₂₃).H :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun z =>
            TensorProduct.lift
              ({ toFun := fun x =>
                  ({ toFun := fun y => connesTensor P₁_₂₃ x (connesTensor P₂₃ y z)
                     map_add' := fun y₁ y₂ => by
                       change connesTensor P₁_₂₃ x (connesTensor P₂₃ (y₁ + y₂) z) =
                         connesTensor P₁_₂₃ x (connesTensor P₂₃ y₁ z) +
                         connesTensor P₁_₂₃ x (connesTensor P₂₃ y₂ z)
                       rw [connesTensor_add_left, connesTensor_add_right]
                     map_smul' := fun s y => by
                       change connesTensor P₁_₂₃ x (connesTensor P₂₃ (s • y) z) =
                         s • connesTensor P₁_₂₃ x (connesTensor P₂₃ y z)
                       rw [connesTensor_smul_left, connesTensor_smul_right] } :
                     C₂.H →ₗ[ℂ] (connesFusion P₁_₂₃).H)
                 map_add' := fun x₁ x₂ => by
                   ext y; change connesTensor P₁_₂₃ (x₁ + x₂) (connesTensor P₂₃ y z) =
                     connesTensor P₁_₂₃ x₁ (connesTensor P₂₃ y z) +
                     connesTensor P₁_₂₃ x₂ (connesTensor P₂₃ y z)
                   rw [connesTensor_add_left]
                 map_smul' := fun s x => by
                   ext y; change connesTensor P₁_₂₃ (s • x) (connesTensor P₂₃ y z) =
                     s • connesTensor P₁_₂₃ x (connesTensor P₂₃ y z)
                   rw [connesTensor_smul_left] } :
                C₁.H →ₗ[ℂ] C₂.H →ₗ[ℂ] (connesFusion P₁_₂₃).H) u
          map_add' := fun z₁ z₂ => by
            induction u using TensorProduct.inductionOn with
            | tmul x y =>
              simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
              rw [connesTensor_add_right, connesTensor_add_right]
            | add _ _ hu₁ hu₂ => simp only [map_add, hu₁, hu₂]; abel
          map_smul' := fun s z => by
            induction u using TensorProduct.inductionOn with
            | tmul x y =>
              simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
              rw [connesTensor_smul_right, connesTensor_smul_right]
            | add _ _ hu₁ hu₂ => simp only [map_add, hu₁, hu₂, smul_add] }
      map_add' := fun u₁ u₂ => by ext z; simp [map_add]
      map_smul' := fun s u => by ext z; simp [map_smul] }

@[simp]
theorem connesTripleL_tmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (x : C₁.H) (y : C₂.H) (z : C₃.H) :
    connesTripleL P₁₂ P₁₂_₃ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      connesTensor P₁₂_₃ (connesTensor P₁₂ x y) z :=
  rfl

@[simp]
theorem connesTripleR_tmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (x : C₁.H) (y : C₂.H) (z : C₃.H) :
    connesTripleR P₂₃ P₁_₂₃ ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      connesTensor P₁_₂₃ x (connesTensor P₂₃ y z) :=
  rfl

theorem denseRange_connesTripleL
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (hcont : ∀ z : C₃.H, Continuous (fun u : (connesFusion P₁₂).H => connesTensor P₁₂_₃ u z)) :
    DenseRange (connesTripleL P₁₂ P₁₂_₃) := by
  let S₀ : Submodule ℂ (connesFusion P₁₂_₃).H := LinearMap.range (connesTripleL P₁₂ P₁₂_₃)
  let S : Submodule ℂ (connesFusion P₁₂_₃).H := S₀.topologicalClosure
  have hS_closed : IsClosed (S : Set (connesFusion P₁₂_₃).H) := S₀.isClosed_topologicalClosure
  have hS_eq : (S : Set (connesFusion P₁₂_₃).H) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    refine (connesPre_denseRange P₁₂_₃).induction_on w hS_closed ?_
    intro pre
    rcases pre with ⟨t, _⟩
    change connesPreMk P₁₂_₃ t ∈ (S : Set (connesFusion P₁₂_₃).H)
    induction t using TensorProduct.inductionOn with
    | tmul u z =>
      have hsub : ∀ v : (connesFusion P₁₂).H,
          connesTensor P₁₂_₃ v z ∈ (S : Set (connesFusion P₁₂_₃).H) := by
        intro v
        refine (connesPre_denseRange P₁₂).induction_on v
          (hS_closed.preimage (hcont z)) ?_
        intro ⟨u₀, _⟩
        refine S₀.le_topologicalClosure ?_
        exact ⟨u₀ ⊗ₜ[ℂ] z, rfl⟩
      exact hsub u
    | add _ _ hu hv =>
      rw [connesPreMk_add]
      exact S.add_mem hu hv
  rw [denseRange_iff_closure_range, ← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
  exact hS_eq

theorem denseRange_connesTripleR
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (hcont : ∀ x : C₁.H, Continuous (fun v : (connesFusion P₂₃).H => connesTensor P₁_₂₃ x v)) :
    DenseRange (connesTripleR P₂₃ P₁_₂₃) := by
  let S₀ : Submodule ℂ (connesFusion P₁_₂₃).H := LinearMap.range (connesTripleR P₂₃ P₁_₂₃)
  let S : Submodule ℂ (connesFusion P₁_₂₃).H := S₀.topologicalClosure
  have hS_closed : IsClosed (S : Set (connesFusion P₁_₂₃).H) := S₀.isClosed_topologicalClosure
  have hS_eq : (S : Set (connesFusion P₁_₂₃).H) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro w
    refine (connesPre_denseRange P₁_₂₃).induction_on w hS_closed ?_
    intro pre
    rcases pre with ⟨t, _⟩
    change connesPreMk P₁_₂₃ t ∈ (S : Set (connesFusion P₁_₂₃).H)
    induction t using TensorProduct.inductionOn with
    | tmul x v =>
      have hsub : ∀ v' : (connesFusion P₂₃).H,
          connesTensor P₁_₂₃ x v' ∈ (S : Set (connesFusion P₁_₂₃).H) := by
        intro v'
        refine (connesPre_denseRange P₂₃).induction_on v'
          (hS_closed.preimage (hcont x)) ?_
        intro ⟨u₀, _⟩
        change connesTensor P₁_₂₃ x (connesPreMk P₂₃ u₀) ∈ (S : Set (connesFusion P₁_₂₃).H)
        induction u₀ using TensorProduct.inductionOn with
        | tmul y z =>
          refine S₀.le_topologicalClosure ?_
          exact ⟨(x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z, rfl⟩
        | add _ _ hu₁ hu₂ =>
          rw [connesPreMk_add, connesTensor_add_right]
          exact S.add_mem hu₁ hu₂
      exact hsub v
    | add _ _ hu hv =>
      rw [connesPreMk_add]
      exact S.add_mem hu hv
  rw [denseRange_iff_closure_range, ← LinearMap.coe_range, ← Submodule.topologicalClosure_coe]
  exact hS_eq

private theorem connesFusion_assoc_isom_tmul
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (hinner : ∀ (x₁ x₂ : C₁.H) (y₁ y₂ : C₂.H) (z₁ z₂ : C₃.H),
      ⟪connesTensor P₁₂_₃ (connesTensor P₁₂ x₁ y₁) z₁,
        connesTensor P₁₂_₃ (connesTensor P₁₂ x₂ y₂) z₂⟫_ℂ =
      ⟪connesTensor P₁_₂₃ x₁ (connesTensor P₂₃ y₁ z₁),
        connesTensor P₁_₂₃ x₂ (connesTensor P₂₃ y₂ z₂)⟫_ℂ)
    (x₁ : C₁.H) (y₁ : C₂.H) (z₁ : C₃.H) (m₂ : (C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H) :
    ⟪connesTripleR P₂₃ P₁_₂₃ ((x₁ ⊗ₜ[ℂ] y₁) ⊗ₜ[ℂ] z₁), connesTripleR P₂₃ P₁_₂₃ m₂⟫_ℂ =
      ⟪connesTripleL P₁₂ P₁₂_₃ ((x₁ ⊗ₜ[ℂ] y₁) ⊗ₜ[ℂ] z₁), connesTripleL P₁₂ P₁₂_₃ m₂⟫_ℂ := by
  induction m₂ using TensorProduct.inductionOn with
  | tmul u₂ z₂ =>
    induction u₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      rw [connesTripleR_tmul, connesTripleR_tmul, connesTripleL_tmul, connesTripleL_tmul]
      exact (hinner x₁ x₂ y₁ y₂ z₁ z₂).symm
    | add _ _ hu hv =>
      simp only [TensorProduct.add_tmul, map_add, inner_add_right] at hu hv ⊢
      rw [hu, hv]
  | add _ _ hu hv =>
    simp only [map_add, inner_add_right] at hu hv ⊢
    rw [hu, hv]

private theorem connesFusion_assoc_isom
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (hinner : ∀ (x₁ x₂ : C₁.H) (y₁ y₂ : C₂.H) (z₁ z₂ : C₃.H),
      ⟪connesTensor P₁₂_₃ (connesTensor P₁₂ x₁ y₁) z₁,
        connesTensor P₁₂_₃ (connesTensor P₁₂ x₂ y₂) z₂⟫_ℂ =
      ⟪connesTensor P₁_₂₃ x₁ (connesTensor P₂₃ y₁ z₁),
        connesTensor P₁_₂₃ x₂ (connesTensor P₂₃ y₂ z₂)⟫_ℂ)
    (m₁ m₂ : (C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H) :
    ⟪connesTripleR P₂₃ P₁_₂₃ m₁, connesTripleR P₂₃ P₁_₂₃ m₂⟫_ℂ =
      ⟪connesTripleL P₁₂ P₁₂_₃ m₁, connesTripleL P₁₂ P₁₂_₃ m₂⟫_ℂ := by
  induction m₁ using TensorProduct.inductionOn with
  | tmul u₁ z₁ =>
    induction u₁ using TensorProduct.inductionOn with
    | tmul x₁ y₁ =>
      exact connesFusion_assoc_isom_tmul P₁₂ P₁₂_₃ P₂₃ P₁_₂₃ hinner x₁ y₁ z₁ m₂
    | add _ _ hu hv =>
      simp only [TensorProduct.add_tmul, map_add, inner_add_left] at hu hv ⊢
      rw [hu, hv]
  | add u v hu hv =>
    have hR : connesTripleR P₂₃ P₁_₂₃ (u + v) =
        connesTripleR P₂₃ P₁_₂₃ u + connesTripleR P₂₃ P₁_₂₃ v :=
      (connesTripleR P₂₃ P₁_₂₃).map_add u v
    have hL : connesTripleL P₁₂ P₁₂_₃ (u + v) =
        connesTripleL P₁₂ P₁₂_₃ u + connesTripleL P₁₂ P₁₂_₃ v :=
      (connesTripleL P₁₂ P₁₂_₃).map_add u v
    rw [hR, hL, inner_add_left, inner_add_left, hu, hv]

private theorem connesFusion_assoc_lAct
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (a : A) (m : (C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H) :
    ∃ m',
      connesTripleL P₁₂ P₁₂_₃ m' = (connesFusion P₁₂_₃).lAct a (connesTripleL P₁₂ P₁₂_₃ m) ∧
      connesTripleR P₂₃ P₁_₂₃ m' = (connesFusion P₁_₂₃).lAct a (connesTripleR P₂₃ P₁_₂₃ m) := by
  refine ⟨TensorProduct.map (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id)
    LinearMap.id m, ?_, ?_⟩
  · induction m using TensorProduct.inductionOn with
    | tmul u z =>
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply, connesTripleL_tmul, connesTripleL_tmul,
          connesFusion_lAct_tensor, connesFusion_lAct_tensor]
        rfl
      | add _ _ hu hv =>
        simp only [TensorProduct.add_tmul, HilbertCorrespondence.lAct, map_add, hu, hv]
    | add _ _ hu hv =>
      simp only [HilbertCorrespondence.lAct, map_add, hu, hv]
  · induction m using TensorProduct.inductionOn with
    | tmul u z =>
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
          LinearMap.id_apply, connesTripleR_tmul, connesTripleR_tmul,
          connesFusion_lAct_tensor]
        rfl
      | add _ _ hu hv =>
        simp only [TensorProduct.add_tmul, HilbertCorrespondence.lAct, map_add, hu, hv]
    | add _ _ hu hv =>
      simp only [HilbertCorrespondence.lAct, map_add, hu, hv]

private theorem connesFusion_assoc_rAct
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (d : D) (m : (C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H) :
    ∃ m',
      connesTripleL P₁₂ P₁₂_₃ m' = (connesFusion P₁₂_₃).rAct (connesTripleL P₁₂ P₁₂_₃ m) d ∧
      connesTripleR P₂₃ P₁_₂₃ m' = (connesFusion P₁_₂₃).rAct (connesTripleR P₂₃ P₁_₂₃ m) d := by
  refine ⟨TensorProduct.map LinearMap.id (C₃.rightRep (MulOpposite.op d)).toLinearMap m,
    ?_, ?_⟩
  · induction m using TensorProduct.inductionOn with
    | tmul u z =>
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, connesTripleL_tmul,
          connesTripleL_tmul, connesFusion_rAct_tensor]
        rfl
      | add _ _ hu hv =>
        simp only [TensorProduct.add_tmul, HilbertCorrespondence.rAct, map_add, hu, hv]
    | add _ _ hu hv =>
      simp only [HilbertCorrespondence.rAct, map_add, hu, hv]
  · induction m using TensorProduct.inductionOn with
    | tmul u z =>
      induction u using TensorProduct.inductionOn with
      | tmul x y =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, connesTripleR_tmul,
          connesTripleR_tmul, connesFusion_rAct_tensor, connesFusion_rAct_tensor]
        rfl
      | add _ _ hu hv =>
        simp only [TensorProduct.add_tmul, HilbertCorrespondence.rAct, map_add, hu, hv]
    | add _ _ hu hv =>
      simp only [HilbertCorrespondence.rAct, map_add, hu, hv]

/-- Associator unitary `(C₁ ⊠ C₂) ⊠ C₃ ≃ᵤ C₁ ⊠ (C₂ ⊠ C₃)` for compatible Connes fusion
packages. -/
def connesFusion_assoc
    {D : Type*} [Ring D] [Algebra ℂ D] [StarRing D]
    {C₃ : HilbertCorrespondence.{u₃, _, _} C D}
    (P₁₂ : ConnesFusionPackage C₁ C₂)
    (P₁₂_₃ : ConnesFusionPackage (connesFusion P₁₂) C₃)
    (P₂₃ : ConnesFusionPackage C₂ C₃)
    (P₁_₂₃ : ConnesFusionPackage C₁ (connesFusion P₂₃))
    (hinner : ∀ (x₁ x₂ : C₁.H) (y₁ y₂ : C₂.H) (z₁ z₂ : C₃.H),
      ⟪connesTensor P₁₂_₃ (connesTensor P₁₂ x₁ y₁) z₁,
        connesTensor P₁₂_₃ (connesTensor P₁₂ x₂ y₂) z₂⟫_ℂ =
      ⟪connesTensor P₁_₂₃ x₁ (connesTensor P₂₃ y₁ z₁),
        connesTensor P₁_₂₃ x₂ (connesTensor P₂₃ y₂ z₂)⟫_ℂ)
    (hcontL : ∀ z : C₃.H, Continuous (fun u : (connesFusion P₁₂).H => connesTensor P₁₂_₃ u z))
    (hcontR : ∀ x : C₁.H, Continuous (fun v : (connesFusion P₂₃).H => connesTensor P₁_₂₃ x v)) :
    HilbertCorrespondenceUnitary (connesFusion P₁₂_₃) (connesFusion P₁_₂₃) :=
  unitaryOfDenseIsometry (C₁ := connesFusion P₁₂_₃) (C₂ := connesFusion P₁_₂₃)
    (M := (C₁.H ⊗[ℂ] C₂.H) ⊗[ℂ] C₃.H)
    (connesTripleL P₁₂ P₁₂_₃) (connesTripleR P₂₃ P₁_₂₃)
    (denseRange_connesTripleL P₁₂ P₁₂_₃ hcontL)
    (denseRange_connesTripleR P₂₃ P₁_₂₃ hcontR)
    (connesFusion_assoc_isom P₁₂ P₁₂_₃ P₂₃ P₁_₂₃ hinner)
    (connesFusion_assoc_lAct P₁₂ P₁₂_₃ P₂₃ P₁_₂₃)
    (connesFusion_assoc_rAct P₁₂ P₁₂_₃ P₂₃ P₁_₂₃)

/-- Left unitor unitary `I ⊠_A C₂ ≃ᵤ C₂` from an isometric dense `A`-`B`-bilinear
multiplication map `(I.H ⊗ C₂.H) →ₗ[ℂ] C₂.H`. -/
def connesFusion_leftUnitor
    (I : HilbertCorrespondence.{u₁, u₁, v} A A)
    (C₂ : HilbertCorrespondence.{u₁, u₂, w} A B)
    (P : ConnesFusionPackage I C₂)
    (lMap : (I.H ⊗[ℂ] C₂.H) →ₗ[ℂ] C₂.H)
    (hinner : ∀ u v : I.H ⊗[ℂ] C₂.H, ⟪lMap u, lMap v⟫_ℂ = P.sesq u v)
    (hdense : DenseRange lMap)
    (hlact : ∀ (a : A) (u : I.H ⊗[ℂ] C₂.H),
      lMap (TensorProduct.map (I.leftRep a).toLinearMap LinearMap.id u) = C₂.lAct a (lMap u))
    (hract : ∀ (b : B) (u : I.H ⊗[ℂ] C₂.H),
      lMap (TensorProduct.map LinearMap.id (C₂.rightRep (MulOpposite.op b)).toLinearMap u) =
        C₂.rAct (lMap u) b) :
    HilbertCorrespondenceUnitary (connesFusion P) C₂ :=
  let ι₁ : ConnesFusionPre P →ₗ[ℂ] (connesFusion P).H :=
    { toFun := fun x =>
        (UniformSpace.Completion.coe' (SeparationQuotient.mk x) :
          UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))
      map_add' := fun x y => by
        change UniformSpace.Completion.coe' (SeparationQuotient.mk (x + y)) =
          UniformSpace.Completion.coe' (SeparationQuotient.mk x) +
          UniformSpace.Completion.coe' (SeparationQuotient.mk y)
        rw [SeparationQuotient.mk_add]
        exact UniformSpace.Completion.coe_add _ _
      map_smul' := fun s x => by
        change UniformSpace.Completion.coe' (SeparationQuotient.mk (s • x)) =
          s • UniformSpace.Completion.coe' (SeparationQuotient.mk x)
        rw [SeparationQuotient.mk_smul]
        exact UniformSpace.Completion.coe_smul s _ }
  let ι₂ : ConnesFusionPre P →ₗ[ℂ] C₂.H :=
    { toFun := fun x => lMap x.toTensor
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun s x => by simp [map_smul] }
  unitaryOfDenseIsometry ι₁ ι₂
    (connesPre_denseRange P)
    (by
      have hrange : Set.range ι₂ = Set.range lMap := by
        ext z
        exact ⟨fun ⟨x, hx⟩ => ⟨x.toTensor, hx⟩, fun ⟨u, hu⟩ => ⟨ConnesFusionPre.mk u, hu⟩⟩
      rw [DenseRange, hrange]
      exact hdense)
    (fun x y => by
      change ⟪lMap x.toTensor, lMap y.toTensor⟫_ℂ =
        ⟪(UniformSpace.Completion.coe' (SeparationQuotient.mk x) :
            UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P))),
          (UniformSpace.Completion.coe' (SeparationQuotient.mk y) :
            UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))⟫_ℂ
      rw [hinner, UniformSpace.Completion.inner_coe]
      rfl)
    (fun a x => by
      refine ⟨connesPreLeftLM P a x, ?_, ?_⟩
      · change (UniformSpace.Completion.coe' (SeparationQuotient.mk (connesPreLeftLM P a x)) :
            (connesFusion P).H) =
          connesComplLeftCLM P a (UniformSpace.Completion.coe' (SeparationQuotient.mk x))
        rw [connesComplLeftCLM_coe]
        rfl
      · exact hlact a x.toTensor)
    (fun b x => by
      refine ⟨connesPreRightLM P b x, ?_, ?_⟩
      · change (UniformSpace.Completion.coe' (SeparationQuotient.mk (connesPreRightLM P b x)) :
            (connesFusion P).H) =
          connesComplRightCLM P (MulOpposite.op b).unop
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x))
        rw [MulOpposite.unop_op, connesComplRightCLM_coe]
        rfl
      · exact hract b x.toTensor)

/-- Right unitor unitary `C₁ ⊠_B I ≃ᵤ C₁` from an isometric dense `A`-`B`-bilinear
multiplication map `(C₁.H ⊗ I.H) →ₗ[ℂ] C₁.H`. -/
def connesFusion_rightUnitor
    (C₁ : HilbertCorrespondence.{u₁, u₂, v} A B)
    (I : HilbertCorrespondence.{u₂, u₂, w} B B)
    (P : ConnesFusionPackage C₁ I)
    (rMap : (C₁.H ⊗[ℂ] I.H) →ₗ[ℂ] C₁.H)
    (hinner : ∀ u v : C₁.H ⊗[ℂ] I.H, ⟪rMap u, rMap v⟫_ℂ = P.sesq u v)
    (hdense : DenseRange rMap)
    (hlact : ∀ (a : A) (u : C₁.H ⊗[ℂ] I.H),
      rMap (TensorProduct.map (C₁.leftRep a).toLinearMap LinearMap.id u) = C₁.lAct a (rMap u))
    (hract : ∀ (b : B) (u : C₁.H ⊗[ℂ] I.H),
      rMap (TensorProduct.map LinearMap.id (I.rightRep (MulOpposite.op b)).toLinearMap u) =
        C₁.rAct (rMap u) b) :
    HilbertCorrespondenceUnitary (connesFusion P) C₁ :=
  let ι₁ : ConnesFusionPre P →ₗ[ℂ] (connesFusion P).H :=
    { toFun := fun x =>
        (UniformSpace.Completion.coe' (SeparationQuotient.mk x) :
          UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))
      map_add' := fun x y => by
        change UniformSpace.Completion.coe' (SeparationQuotient.mk (x + y)) =
          UniformSpace.Completion.coe' (SeparationQuotient.mk x) +
          UniformSpace.Completion.coe' (SeparationQuotient.mk y)
        rw [SeparationQuotient.mk_add]
        exact UniformSpace.Completion.coe_add _ _
      map_smul' := fun s x => by
        change UniformSpace.Completion.coe' (SeparationQuotient.mk (s • x)) =
          s • UniformSpace.Completion.coe' (SeparationQuotient.mk x)
        rw [SeparationQuotient.mk_smul]
        exact UniformSpace.Completion.coe_smul s _ }
  let ι₂ : ConnesFusionPre P →ₗ[ℂ] C₁.H :=
    { toFun := fun x => rMap x.toTensor
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun s x => by simp [map_smul] }
  unitaryOfDenseIsometry ι₁ ι₂
    (connesPre_denseRange P)
    (by
      have hrange : Set.range ι₂ = Set.range rMap := by
        ext z
        exact ⟨fun ⟨x, hx⟩ => ⟨x.toTensor, hx⟩, fun ⟨u, hu⟩ => ⟨ConnesFusionPre.mk u, hu⟩⟩
      rw [DenseRange, hrange]
      exact hdense)
    (fun x y => by
      change ⟪rMap x.toTensor, rMap y.toTensor⟫_ℂ =
        ⟪(UniformSpace.Completion.coe' (SeparationQuotient.mk x) :
            UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P))),
          (UniformSpace.Completion.coe' (SeparationQuotient.mk y) :
            UniformSpace.Completion (SeparationQuotient (ConnesFusionPre P)))⟫_ℂ
      rw [hinner, UniformSpace.Completion.inner_coe]
      rfl)
    (fun a x => by
      refine ⟨connesPreLeftLM P a x, ?_, ?_⟩
      · change (UniformSpace.Completion.coe' (SeparationQuotient.mk (connesPreLeftLM P a x)) :
            (connesFusion P).H) =
          connesComplLeftCLM P a (UniformSpace.Completion.coe' (SeparationQuotient.mk x))
        rw [connesComplLeftCLM_coe]
        rfl
      · exact hlact a x.toTensor)
    (fun b x => by
      refine ⟨connesPreRightLM P b x, ?_, ?_⟩
      · change (UniformSpace.Completion.coe' (SeparationQuotient.mk (connesPreRightLM P b x)) :
            (connesFusion P).H) =
          connesComplRightCLM P (MulOpposite.op b).unop
            (UniformSpace.Completion.coe' (SeparationQuotient.mk x))
        rw [MulOpposite.unop_op, connesComplRightCLM_coe]
        rfl
      · exact hract b x.toTensor)

end ConnesFusionConstruction

end ConnesFusion

/-! =========================================================================
    5. Morita Equivalence via Invertible Correspondences & Commutant Iso
    ========================================================================= -/

section MoritaAndCommutants

section Whiskering

variable {A : Type u₁} {B : Type u₂} {C : Type u₃}
variable [Ring A] [Algebra ℂ A] [StarRing A]
variable [Ring B] [Algebra ℂ B] [StarRing B]
variable [Ring C] [Algebra ℂ C] [StarRing C]

private theorem whiskerLeft_bal
    (C₁ : StarAlgCorrespondence A B)
    {C₂ D₂ : StarAlgCorrespondence B C}
    (f : StarAlgCorrespondenceHom C₂ D₂)
    (x : C₁.H) (b : B) (y : C₂.H) :
    ((rtmul C₁ D₂ (C₁.rAct x b)).comp f.toLinearMap) y =
      ((rtmul C₁ D₂ x).comp f.toLinearMap) (C₂.lAct b y) := by
  change rtmul C₁ D₂ (C₁.rAct x b) (f.toLinearMap y) =
    rtmul C₁ D₂ x (f.toLinearMap (C₂.lAct b y))
  rw [f.map_lAct']
  exact rtmul_balanced C₁ D₂ x b (f.toLinearMap y)

private def whiskerLeftLM
    (C₁ : StarAlgCorrespondence A B)
    {C₂ D₂ : StarAlgCorrespondence B C}
    (f : StarAlgCorrespondenceHom C₂ D₂) :
    (relTensor C₁ C₂).H →ₗ[ℂ] (relTensor C₁ D₂).H := by
  letI : AddCommGroup C₁.H := C₁.addCommGroup
  letI : AddCommMonoid C₁.H := C₁.addCommGroup.toAddCommMonoid
  letI : Module ℂ C₁.H := C₁.moduleℂ
  letI : DistribMulAction ℂ C₁.H := C₁.moduleℂ.toDistribMulAction
  letI : MulAction ℂ C₁.H := C₁.moduleℂ.toMulAction
  letI : SMul ℂ C₁.H := C₁.moduleℂ.toSMul
  letI : AddCommGroup C₂.H := C₂.addCommGroup
  letI : AddCommMonoid C₂.H := C₂.addCommGroup.toAddCommMonoid
  letI : Module ℂ C₂.H := C₂.moduleℂ
  letI : DistribMulAction ℂ C₂.H := C₂.moduleℂ.toDistribMulAction
  letI : MulAction ℂ C₂.H := C₂.moduleℂ.toMulAction
  letI : SMul ℂ C₂.H := C₂.moduleℂ.toSMul
  letI : AddCommGroup D₂.H := D₂.addCommGroup
  letI : AddCommMonoid D₂.H := D₂.addCommGroup.toAddCommMonoid
  letI : Module ℂ D₂.H := D₂.moduleℂ
  letI : DistribMulAction ℂ D₂.H := D₂.moduleℂ.toDistribMulAction
  letI : MulAction ℂ D₂.H := D₂.moduleℂ.toMulAction
  letI : SMul ℂ D₂.H := D₂.moduleℂ.toSMul
  let g : C₁.H →ₗ[ℂ] C₂.H →ₗ[ℂ] RelativeTensorAlgebraic C₁ D₂ :=
    { toFun := fun x => (rtmul C₁ D₂ x).comp f.toLinearMap
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun s x => by ext y; simp }
  exact RelativeTensor.lift (C₁ := C₁) (C₂ := C₂) g (whiskerLeft_bal C₁ f)

/-- Left whiskering of a homomorphism of `StarAlgCorrespondence`s by `C₁`. -/
def StarAlgCorrespondenceHom.whiskerLeft
    (C₁ : StarAlgCorrespondence A B)
    {C₂ D₂ : StarAlgCorrespondence B C}
    (f : StarAlgCorrespondenceHom C₂ D₂) :
    StarAlgCorrespondenceHom (relTensor C₁ C₂) (relTensor C₁ D₂) :=
  StarAlgCorrespondenceHom.mk
    (whiskerLeftLM C₁ f)
    (fun a z => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          change whiskerLeftLM C₁ f (rtmul C₁ C₂ (C₁.lAct a x) y) =
            (relTensor C₁ D₂).lAct a (whiskerLeftLM C₁ f (rtmul C₁ C₂ x y))
          rw [whiskerLeftLM, RelativeTensor.lift_rtmul, RelativeTensor.lift_rtmul]
          change rtmul C₁ D₂ (C₁.lAct a x) (f.toLinearMap y) =
            (relTensor C₁ D₂).lAct a (rtmul C₁ D₂ x (f.toLinearMap y))
          rw [relTensor_lAct_rtmul]
        | add u v hu hv =>
          have h1 : (relTensor C₁ C₂).lAct a (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
              (relTensor C₁ C₂).lAct a (Submodule.Quotient.mk u) +
                (relTensor C₁ C₂).lAct a (Submodule.Quotient.mk v) :=
            ((relTensor C₁ C₂).lAction a).map_add _ _
          have h2 : (relTensor C₁ D₂).lAct a
                (whiskerLeftLM C₁ f (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) =
              (relTensor C₁ D₂).lAct a (whiskerLeftLM C₁ f (Submodule.Quotient.mk u)) +
                (relTensor C₁ D₂).lAct a (whiskerLeftLM C₁ f (Submodule.Quotient.mk v)) := by
            rw [LinearMap.map_add]
            exact ((relTensor C₁ D₂).lAction a).map_add _ _
          change whiskerLeftLM C₁ f
              ((relTensor C₁ C₂).lAct a (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) =
            (relTensor C₁ D₂).lAct a
              (whiskerLeftLM C₁ f (Submodule.Quotient.mk u + Submodule.Quotient.mk v))
          rw [h1, LinearMap.map_add, h2, hu, hv])
    (fun z c => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          change whiskerLeftLM C₁ f (rtmul C₁ C₂ x (C₂.rAct y c)) =
            (relTensor C₁ D₂).rAct (whiskerLeftLM C₁ f (rtmul C₁ C₂ x y)) c
          rw [whiskerLeftLM, RelativeTensor.lift_rtmul, RelativeTensor.lift_rtmul]
          change rtmul C₁ D₂ x (f.toLinearMap (C₂.rAct y c)) =
            (relTensor C₁ D₂).rAct (rtmul C₁ D₂ x (f.toLinearMap y)) c
          rw [f.map_rAct', relTensor_rAct_rtmul]
        | add u v hu hv =>
          have h1 : (relTensor C₁ C₂).rAct (Submodule.Quotient.mk u + Submodule.Quotient.mk v) c =
              (relTensor C₁ C₂).rAct (Submodule.Quotient.mk u) c +
                (relTensor C₁ C₂).rAct (Submodule.Quotient.mk v) c :=
            ((relTensor C₁ C₂).rAction (MulOpposite.op c)).map_add _ _
          have h2 : (relTensor C₁ D₂).rAct
                (whiskerLeftLM C₁ f (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) c =
              (relTensor C₁ D₂).rAct (whiskerLeftLM C₁ f (Submodule.Quotient.mk u)) c +
                (relTensor C₁ D₂).rAct (whiskerLeftLM C₁ f (Submodule.Quotient.mk v)) c := by
            rw [LinearMap.map_add]
            exact ((relTensor C₁ D₂).rAction (MulOpposite.op c)).map_add _ _
          change whiskerLeftLM C₁ f
              ((relTensor C₁ C₂).rAct (Submodule.Quotient.mk u + Submodule.Quotient.mk v) c) =
            (relTensor C₁ D₂).rAct
              (whiskerLeftLM C₁ f (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) c
          rw [h1, LinearMap.map_add, h2, hu, hv])

@[simp] theorem StarAlgCorrespondenceHom.whiskerLeft_rtmul
    (C₁ : StarAlgCorrespondence A B)
    {C₂ D₂ : StarAlgCorrespondence B C}
    (f : StarAlgCorrespondenceHom C₂ D₂) (x : C₁.H) (y : C₂.H) :
    StarAlgCorrespondenceHom.whiskerLeft C₁ f (rtmul C₁ C₂ x y) = rtmul C₁ D₂ x (f y) := by
  change whiskerLeftLM C₁ f (rtmul C₁ C₂ x y) = rtmul C₁ D₂ x (f y)
  rw [whiskerLeftLM, RelativeTensor.lift_rtmul]
  rfl

private theorem whiskerRight_bal
    {C₁ D₁ : StarAlgCorrespondence A B}
    (f : StarAlgCorrespondenceHom C₁ D₁)
    (C₂ : StarAlgCorrespondence B C)
    (x : C₁.H) (b : B) (y : C₂.H) :
    ((rtmul D₁ C₂).comp f.toLinearMap) (C₁.rAct x b) y =
      ((rtmul D₁ C₂).comp f.toLinearMap) x (C₂.lAct b y) := by
  dsimp
  change rtmul D₁ C₂ (f.toLinearMap (C₁.rAct x b)) y =
    rtmul D₁ C₂ (f.toLinearMap x) (C₂.lAct b y)
  rw [f.map_rAct']
  exact rtmul_balanced D₁ C₂ (f.toLinearMap x) b y

private def whiskerRightLM
    {C₁ D₁ : StarAlgCorrespondence A B}
    (f : StarAlgCorrespondenceHom C₁ D₁)
    (C₂ : StarAlgCorrespondence B C) :
    (relTensor C₁ C₂).H →ₗ[ℂ] (relTensor D₁ C₂).H :=
  RelativeTensor.lift ((rtmul D₁ C₂).comp f.toLinearMap) (whiskerRight_bal f C₂)

/-- Right whiskering of a homomorphism of `StarAlgCorrespondence`s by `C₂`. -/
def StarAlgCorrespondenceHom.whiskerRight
    {C₁ D₁ : StarAlgCorrespondence A B}
    (f : StarAlgCorrespondenceHom C₁ D₁)
    (C₂ : StarAlgCorrespondence B C) :
    StarAlgCorrespondenceHom (relTensor C₁ C₂) (relTensor D₁ C₂) :=
  StarAlgCorrespondenceHom.mk
    (whiskerRightLM f C₂)
    (fun a z => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          change whiskerRightLM f C₂ (rtmul C₁ C₂ (C₁.lAct a x) y) =
            (relTensor D₁ C₂).lAct a (whiskerRightLM f C₂ (rtmul C₁ C₂ x y))
          rw [whiskerRightLM, RelativeTensor.lift_rtmul, RelativeTensor.lift_rtmul]
          dsimp
          rw [relTensor_lAct_rtmul, f.map_lAct']
        | add u v hu hv =>
          have h1 : (relTensor C₁ C₂).lAct a (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
              (relTensor C₁ C₂).lAct a (Submodule.Quotient.mk u) +
                (relTensor C₁ C₂).lAct a (Submodule.Quotient.mk v) :=
            ((relTensor C₁ C₂).lAction a).map_add _ _
          have h2 : (relTensor D₁ C₂).lAct a
                (whiskerRightLM f C₂ (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) =
              (relTensor D₁ C₂).lAct a (whiskerRightLM f C₂ (Submodule.Quotient.mk u)) +
                (relTensor D₁ C₂).lAct a (whiskerRightLM f C₂ (Submodule.Quotient.mk v)) := by
            rw [LinearMap.map_add]
            exact ((relTensor D₁ C₂).lAction a).map_add _ _
          change whiskerRightLM f C₂
              ((relTensor C₁ C₂).lAct a (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) =
            (relTensor D₁ C₂).lAct a
              (whiskerRightLM f C₂ (Submodule.Quotient.mk u + Submodule.Quotient.mk v))
          rw [h1, LinearMap.map_add, h2, hu, hv])
    (fun z c => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul x y =>
          change whiskerRightLM f C₂ (rtmul C₁ C₂ x (C₂.rAct y c)) =
            (relTensor D₁ C₂).rAct (whiskerRightLM f C₂ (rtmul C₁ C₂ x y)) c
          rw [whiskerRightLM, RelativeTensor.lift_rtmul, RelativeTensor.lift_rtmul]
          dsimp
          rw [relTensor_rAct_rtmul]
        | add u v hu hv =>
          have h1 : (relTensor C₁ C₂).rAct (Submodule.Quotient.mk u + Submodule.Quotient.mk v) c =
              (relTensor C₁ C₂).rAct (Submodule.Quotient.mk u) c +
                (relTensor C₁ C₂).rAct (Submodule.Quotient.mk v) c :=
            ((relTensor C₁ C₂).rAction (MulOpposite.op c)).map_add _ _
          have h2 : (relTensor D₁ C₂).rAct
                (whiskerRightLM f C₂ (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) c =
              (relTensor D₁ C₂).rAct (whiskerRightLM f C₂ (Submodule.Quotient.mk u)) c +
                (relTensor D₁ C₂).rAct (whiskerRightLM f C₂ (Submodule.Quotient.mk v)) c := by
            rw [LinearMap.map_add]
            exact ((relTensor D₁ C₂).rAction (MulOpposite.op c)).map_add _ _
          change whiskerRightLM f C₂
              ((relTensor C₁ C₂).rAct (Submodule.Quotient.mk u + Submodule.Quotient.mk v) c) =
            (relTensor D₁ C₂).rAct
              (whiskerRightLM f C₂ (Submodule.Quotient.mk u + Submodule.Quotient.mk v)) c
          rw [h1, LinearMap.map_add, h2, hu, hv])

@[simp] theorem StarAlgCorrespondenceHom.whiskerRight_rtmul
    {C₁ D₁ : StarAlgCorrespondence A B}
    (f : StarAlgCorrespondenceHom C₁ D₁)
    (C₂ : StarAlgCorrespondence B C) (x : C₁.H) (y : C₂.H) :
    StarAlgCorrespondenceHom.whiskerRight f C₂ (rtmul C₁ C₂ x y) = rtmul D₁ C₂ (f x) y := by
  change whiskerRightLM f C₂ (rtmul C₁ C₂ x y) = rtmul D₁ C₂ (f x) y
  exact RelativeTensor.lift_rtmul ((rtmul D₁ C₂).comp f.toLinearMap) (whiskerRight_bal f C₂) x y

/-- Left whiskering of an equivalence of `StarAlgCorrespondence`s by `C₁`. -/
def StarAlgCorrespondenceEquiv.whiskerLeft
    (C₁ : StarAlgCorrespondence A B)
    {C₂ D₂ : StarAlgCorrespondence B C}
    (e : StarAlgCorrespondenceEquiv C₂ D₂) :
    StarAlgCorrespondenceEquiv (relTensor C₁ C₂) (relTensor C₁ D₂) :=
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom)
    (StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom)
    (by
      have hpt : ∀ z : (relTensor C₁ C₂).H,
          StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom
            (StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom z) = z := by
        intro z
        induction z using Submodule.Quotient.induction_on with
        | H t =>
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            change StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom
                (StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom (rtmul C₁ C₂ x y)) =
              rtmul C₁ C₂ x y
            rw [StarAlgCorrespondenceHom.whiskerLeft_rtmul,
              StarAlgCorrespondenceHom.whiskerLeft_rtmul]
            exact congrArg (rtmul C₁ C₂ x)
              (congrArg (fun φ : StarAlgCorrespondenceHom C₂ C₂ => φ y) e.left_inv)
          | add u v hu hv =>
            have ha : StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom
                  (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
                StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom (Submodule.Quotient.mk u) +
                  StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom (Submodule.Quotient.mk v) :=
              (StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom).toLinearMap.map_add _ _
            have hb : ∀ p q : (relTensor C₁ D₂).H,
                StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom (p + q) =
                  StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom p +
                    StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom q :=
              (StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom).toLinearMap.map_add
            rw [Submodule.Quotient.mk_add, ha, hb, hu, hv]
      ext z
      exact hpt z)
    (by
      have hpt : ∀ z : (relTensor C₁ D₂).H,
          StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom
            (StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom z) = z := by
        intro z
        induction z using Submodule.Quotient.induction_on with
        | H t =>
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            change StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom
                (StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom (rtmul C₁ D₂ x y)) =
              rtmul C₁ D₂ x y
            rw [StarAlgCorrespondenceHom.whiskerLeft_rtmul,
              StarAlgCorrespondenceHom.whiskerLeft_rtmul]
            exact congrArg (rtmul C₁ D₂ x)
              (congrArg (fun φ : StarAlgCorrespondenceHom D₂ D₂ => φ y) e.right_inv)
          | add u v hu hv =>
            have ha : StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom
                  (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
                StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom (Submodule.Quotient.mk u) +
                  StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom (Submodule.Quotient.mk v) :=
              (StarAlgCorrespondenceHom.whiskerLeft C₁ e.invHom).toLinearMap.map_add _ _
            have hb : ∀ p q : (relTensor C₁ C₂).H,
                StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom (p + q) =
                  StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom p +
                    StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom q :=
              (StarAlgCorrespondenceHom.whiskerLeft C₁ e.toHom).toLinearMap.map_add
            rw [Submodule.Quotient.mk_add, ha, hb, hu, hv]
      ext z
      exact hpt z)

/-- Right whiskering of an equivalence of `StarAlgCorrespondence`s by `C₂`. -/
def StarAlgCorrespondenceEquiv.whiskerRight
    {C₁ D₁ : StarAlgCorrespondence A B}
    (e : StarAlgCorrespondenceEquiv C₁ D₁)
    (C₂ : StarAlgCorrespondence B C) :
    StarAlgCorrespondenceEquiv (relTensor C₁ C₂) (relTensor D₁ C₂) :=
  StarAlgCorrespondenceEquiv.mk
    (StarAlgCorrespondenceHom.whiskerRight e.toHom C₂)
    (StarAlgCorrespondenceHom.whiskerRight e.invHom C₂)
    (by
      have hpt : ∀ z : (relTensor C₁ C₂).H,
          StarAlgCorrespondenceHom.whiskerRight e.invHom C₂
            (StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ z) = z := by
        intro z
        induction z using Submodule.Quotient.induction_on with
        | H t =>
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            change StarAlgCorrespondenceHom.whiskerRight e.invHom C₂
                (StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ (rtmul C₁ C₂ x y)) =
              rtmul C₁ C₂ x y
            rw [StarAlgCorrespondenceHom.whiskerRight_rtmul,
              StarAlgCorrespondenceHom.whiskerRight_rtmul]
            exact congrArg (fun x' => rtmul C₁ C₂ x' y)
              (congrArg (fun φ : StarAlgCorrespondenceHom C₁ C₁ => φ x) e.left_inv)
          | add u v hu hv =>
            have ha : StarAlgCorrespondenceHom.whiskerRight e.toHom C₂
                  (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
                StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ (Submodule.Quotient.mk u) +
                  StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ (Submodule.Quotient.mk v) :=
              (StarAlgCorrespondenceHom.whiskerRight e.toHom C₂).toLinearMap.map_add _ _
            have hb : ∀ p q : (relTensor D₁ C₂).H,
                StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ (p + q) =
                  StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ p +
                    StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ q :=
              (StarAlgCorrespondenceHom.whiskerRight e.invHom C₂).toLinearMap.map_add
            rw [Submodule.Quotient.mk_add, ha, hb, hu, hv]
      ext z
      exact hpt z)
    (by
      have hpt : ∀ z : (relTensor D₁ C₂).H,
          StarAlgCorrespondenceHom.whiskerRight e.toHom C₂
            (StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ z) = z := by
        intro z
        induction z using Submodule.Quotient.induction_on with
        | H t =>
          induction t using TensorProduct.inductionOn with
          | tmul x y =>
            change StarAlgCorrespondenceHom.whiskerRight e.toHom C₂
                (StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ (rtmul D₁ C₂ x y)) =
              rtmul D₁ C₂ x y
            rw [StarAlgCorrespondenceHom.whiskerRight_rtmul,
              StarAlgCorrespondenceHom.whiskerRight_rtmul]
            exact congrArg (fun x' => rtmul D₁ C₂ x' y)
              (congrArg (fun φ : StarAlgCorrespondenceHom D₁ D₁ => φ x) e.right_inv)
          | add u v hu hv =>
            have ha : StarAlgCorrespondenceHom.whiskerRight e.invHom C₂
                  (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
                StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ (Submodule.Quotient.mk u) +
                  StarAlgCorrespondenceHom.whiskerRight e.invHom C₂ (Submodule.Quotient.mk v) :=
              (StarAlgCorrespondenceHom.whiskerRight e.invHom C₂).toLinearMap.map_add _ _
            have hb : ∀ p q : (relTensor C₁ C₂).H,
                StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ (p + q) =
                  StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ p +
                    StarAlgCorrespondenceHom.whiskerRight e.toHom C₂ q :=
              (StarAlgCorrespondenceHom.whiskerRight e.toHom C₂).toLinearMap.map_add
            rw [Submodule.Quotient.mk_add, ha, hb, hu, hv]
      ext z
      exact hpt z)

end Whiskering

open CategoryTheory
open scoped ModuleCat.Algebra

/-! ### 5.1 Invertible correspondences & bridge to Mathlib `MoritaEquivalence` -/

/-- Universe-lifted carrier `ULift.{v} A` with explicit `AddCommGroup` and `Module ℂ` instances
free of `ULift` universe/typeclass diamonds. -/
def ULiftCarrier.{v_lift, u_base} (A : Type u_base) : Type (max u_base v_lift) :=
  { _val : ULift.{v_lift, u_base} A // True }

namespace ULiftCarrier

@[reducible] def mk.{v_lift, u_base} {A : Type u_base} (down : A) :
    ULiftCarrier.{v_lift, u_base} A :=
  ⟨ULift.up down, trivial⟩

@[reducible] def down.{v_lift, u_base} {A : Type u_base}
    (x : ULiftCarrier.{v_lift, u_base} A) : A :=
  x.1.down

@[ext] theorem ext.{v_lift, u_base} {A : Type u_base}
    {x y : ULiftCarrier.{v_lift, u_base} A} (h : x.down = y.down) : x = y := by
  rcases x with ⟨⟨x⟩, _⟩
  rcases y with ⟨⟨y⟩, _⟩
  exact Subtype.ext (congrArg ULift.up h)

end ULiftCarrier

instance instZeroULiftCarrier (A : Type u₁) [Zero A] : Zero (ULiftCarrier.{v} A) :=
  ⟨ULiftCarrier.mk 0⟩
instance instAddULiftCarrier (A : Type u₁) [Add A] : Add (ULiftCarrier.{v} A) :=
  ⟨fun x y => ULiftCarrier.mk (x.down + y.down)⟩
instance instNegULiftCarrier (A : Type u₁) [Neg A] : Neg (ULiftCarrier.{v} A) :=
  ⟨fun x => ULiftCarrier.mk (-x.down)⟩
instance instSubULiftCarrier (A : Type u₁) [Sub A] : Sub (ULiftCarrier.{v} A) :=
  ⟨fun x y => ULiftCarrier.mk (x.down - y.down)⟩
instance instSMulNatULiftCarrier (A : Type u₁) [SMul ℕ A] : SMul ℕ (ULiftCarrier.{v} A) :=
  ⟨fun n x => ULiftCarrier.mk (n • x.down)⟩
instance instSMulIntULiftCarrier (A : Type u₁) [SMul ℤ A] : SMul ℤ (ULiftCarrier.{v} A) :=
  ⟨fun k x => ULiftCarrier.mk (k • x.down)⟩

instance instAddCommGroupULiftCarrier (A : Type u₁) [Ring A] :
    AddCommGroup (ULiftCarrier.{v} A) :=
  Function.Injective.addCommGroup ULiftCarrier.down
    (fun _ _ h => ULiftCarrier.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleULiftCarrier (A : Type u₁) [Ring A] [Algebra ℂ A] :
    Module ℂ (ULiftCarrier.{v} A) where
  smul c x := ULiftCarrier.mk (c • x.down)
  one_smul x := ULiftCarrier.ext (one_smul ℂ x.down)
  mul_smul c₁ c₂ x := ULiftCarrier.ext (mul_smul c₁ c₂ x.down)
  smul_zero c := ULiftCarrier.ext (smul_zero c)
  smul_add c x y := ULiftCarrier.ext (smul_add c x.down y.down)
  add_smul c₁ c₂ x := ULiftCarrier.ext (add_smul c₁ c₂ x.down)
  zero_smul x := ULiftCarrier.ext (zero_smul ℂ x.down)

/-- Universe-lifted identity correspondence `ULiftCarrier.{v} A` as an `A`-`A`-correspondence
in `Type (max u₁ v)`. -/
def StarAlgCorrespondence.identityLift
    (A : Type u₁) [Ring A] [Algebra ℂ A] [StarRing A] :
    StarAlgCorrespondence.{u₁, u₁, max u₁ v} A A :=
  StarAlgCorrespondence.mk (ULiftCarrier.{v} A)
    { toFun := fun a =>
        { toFun := fun x => ULiftCarrier.mk (a * x.down)
          map_add' := fun x y => ULiftCarrier.ext (mul_add a x.down y.down)
          map_smul' := fun c x => ULiftCarrier.ext (mul_smul_comm c a x.down) }
      map_one' := by ext x; exact (one_mul x.down)
      map_mul' := fun a₁ a₂ => by ext x; exact (mul_assoc a₁ a₂ x.down)
      map_zero' := by ext x; exact (zero_mul x.down)
      map_add' := fun a₁ a₂ => by ext x; exact (add_mul a₁ a₂ x.down)
      commutes' := fun c => by ext x; exact (Algebra.smul_def c x.down).symm }
    { toFun := fun b =>
        { toFun := fun x => ULiftCarrier.mk (x.down * b.unop)
          map_add' := fun x y => ULiftCarrier.ext (add_mul x.down y.down b.unop)
          map_smul' := fun c x => ULiftCarrier.ext (smul_mul_assoc c x.down b.unop) }
      map_one' := by ext x; exact (mul_one x.down)
      map_mul' := fun b₁ b₂ => by
        ext x
        exact (mul_assoc x.down b₂.unop b₁.unop).symm
      map_zero' := by ext x; exact (mul_zero x.down)
      map_add' := fun b₁ b₂ => by ext x; exact (mul_add x.down b₁.unop b₂.unop)
      commutes' := fun c => by
        ext x
        change x.down * algebraMap ℂ A c = c • x.down
        rw [← Algebra.commutes, Algebra.smul_def] }
    (fun a b => by
      ext x
      exact (mul_assoc a x.down b).symm)

private def downId {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (x : (StarAlgCorrespondence.identityLift.{u₁, v} A).H) : A :=
  ULiftCarrier.down x

private def upId {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (a : A) : (StarAlgCorrespondence.identityLift.{u₁, v} A).H :=
  ULiftCarrier.mk a

@[simp] private theorem downId_add {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (x y : (StarAlgCorrespondence.identityLift.{u₁, v} A).H) :
    downId (x + y) = downId x + downId y := rfl

@[simp] private theorem downId_smul {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (c : ℂ) (x : (StarAlgCorrespondence.identityLift.{u₁, v} A).H) :
    downId (c • x) = c • downId x := rfl

@[simp] private theorem downId_zsmul {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (k : ℤ) (x : (StarAlgCorrespondence.identityLift.{u₁, v} A).H) :
    downId (k • x) = k • downId x := rfl

@[simp] private theorem downId_upId {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (a : A) : downId (upId.{u₁, v} a) = a := rfl

@[simp] private theorem downId_lAct {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (a : A) (x : (StarAlgCorrespondence.identityLift.{u₁, v} A).H) :
    downId ((StarAlgCorrespondence.identityLift.{u₁, v} A).lAct a x) = a * downId x := rfl

@[simp] private theorem downId_rAct {A : Type u₁} [Ring A] [Algebra ℂ A] [StarRing A]
    (x : (StarAlgCorrespondence.identityLift.{u₁, v} A).H) (a : A) :
    downId ((StarAlgCorrespondence.identityLift.{u₁, v} A).rAct x a) = downId x * a := rfl

/-- Left contraction `(identityLift A) ⊗_A M →ₗ[ℂ] M` matching `relTensorRightLiftContraction`. -/
def relTensorLeftLiftContraction
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B) :
    (relTensor (StarAlgCorrespondence.identityLift.{u₁, u₂} A) M).H →ₗ[ℂ] M.H :=
  RelativeTensor.lift
    (C₁ := StarAlgCorrespondence.identityLift.{u₁, u₂} A) (C₂ := M)
    (LinearMap.mk₂ ℂ (fun a m => M.lAct (downId a) m)
      (fun a₁ a₂ m => by rw [downId_add, M.lAct_add])
      (fun c a m => by
        rw [downId_smul, Algebra.smul_def]
        change (M.lAction (algebraMap ℂ A c * downId a)) m = _
        rw [map_mul, Module.End.mul_apply, AlgHom.commutes]
        rfl)
      (fun _ _ _ => map_add _ _ _)
      (fun _ _ _ => map_smul _ _ _))
    (fun a a' m => by
      change M.lAct (downId ((StarAlgCorrespondence.identityLift.{u₁, u₂} A).rAct a a')) m =
        M.lAct (downId a) (M.lAct a' m)
      rw [downId_rAct, M.lAct_mul])

/-- Right contraction `M ⊗_B (identityLift B) →ₗ[ℂ] M` used to formulate the bicategorical
triangle identity in `CorrespondenceMoritaEquivalence`. -/
def relTensorRightLiftContraction
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B) :
    (relTensor M (StarAlgCorrespondence.identityLift.{u₂, u₁} B)).H →ₗ[ℂ] M.H :=
  RelativeTensor.lift
    (C₁ := M) (C₂ := StarAlgCorrespondence.identityLift.{u₂, u₁} B)
    (LinearMap.mk₂ ℂ (fun m b => M.rAct m (downId b))
      (fun m₁ m₂ b => (M.rAction (MulOpposite.op (downId b))).map_add m₁ m₂)
      (fun c m b => (M.rAction (MulOpposite.op (downId b))).map_smul c m)
      (fun m b₁ b₂ => by rw [downId_add, M.rAct_add])
      (fun c m b => by
        rw [downId_smul, Algebra.smul_def]
        change (M.rAction (MulOpposite.op (algebraMap ℂ B c * downId b))) m = _
        rw [MulOpposite.op_mul, map_mul, Module.End.mul_apply]
        have hc : MulOpposite.op (algebraMap ℂ B c) = algebraMap ℂ Bᵐᵒᵖ c := rfl
        rw [hc, AlgHom.commutes]
        change (M.rAction (MulOpposite.op (downId b))) (c • m) = c • M.rAct m (downId b)
        exact LinearMap.map_smul (M.rAction (MulOpposite.op (downId b))) c m))
    (fun m b' b => by
      change M.rAct (M.rAct m b') (downId b) =
        M.rAct m (downId ((StarAlgCorrespondence.identityLift.{u₂, u₁} B).lAct b' b))
      rw [downId_lAct, M.rAct_mul])

/-- A Morita equivalence between unital `ℂ`-`*`-algebras `A` and `B` presented by an
invertible pair of `StarAlgCorrespondence`s with two-sided bimodule isomorphisms
`ULiftCarrier B ≃ N ⊗_A M` (`unit`) and `M ⊗_B N ≃ ULiftCarrier A` (`counit`) satisfying
the bicategorical triangle identity. -/
def CorrespondenceMoritaEquivalence
    (A : Type u₁) (B : Type u₂)
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B] : Type (max u₁ u₂ + 1) :=
  { d : Σ (forward : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
      (backward : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A),
      StarAlgCorrespondenceEquiv
        (StarAlgCorrespondence.identityLift.{u₂, u₁} B) (relTensor backward forward) ×
      StarAlgCorrespondenceEquiv
        (relTensor forward backward) (StarAlgCorrespondence.identityLift.{u₁, u₂} A) //
    ∀ x : (relTensor d.1 (StarAlgCorrespondence.identityLift.{u₂, u₁} B)).H,
      relTensorLeftLiftContraction d.1
        ((StarAlgCorrespondenceEquiv.whiskerRight d.2.2.2 d.1).toHom
          ((relTensor_assoc d.1 d.2.1 d.1).invHom
            ((StarAlgCorrespondenceEquiv.whiskerLeft d.1 d.2.2.1).toHom x))) =
      relTensorRightLiftContraction d.1 x }

namespace CorrespondenceMoritaEquivalence

@[reducible] def mk
    {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A]
    [Ring B] [Algebra ℂ B] [StarRing B]
    (forward : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (backward : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (unit : StarAlgCorrespondenceEquiv
      (StarAlgCorrespondence.identityLift.{u₂, u₁} B) (relTensor backward forward))
    (counit : StarAlgCorrespondenceEquiv
      (relTensor forward backward) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (triangle_left : ∀ x : (relTensor forward (StarAlgCorrespondence.identityLift.{u₂, u₁} B)).H,
      relTensorLeftLiftContraction forward
        ((StarAlgCorrespondenceEquiv.whiskerRight counit forward).toHom
          ((relTensor_assoc forward backward forward).invHom
            ((StarAlgCorrespondenceEquiv.whiskerLeft forward unit).toHom x))) =
      relTensorRightLiftContraction forward x) :
    CorrespondenceMoritaEquivalence A B :=
  ⟨⟨forward, backward, unit, counit⟩, triangle_left⟩

@[reducible] def forward {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B]
    (E : CorrespondenceMoritaEquivalence A B) :
    StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B :=
  E.1.1

@[reducible] def backward {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B]
    (E : CorrespondenceMoritaEquivalence A B) :
    StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A :=
  E.1.2.1

@[reducible] def unit {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B]
    (E : CorrespondenceMoritaEquivalence A B) :
    StarAlgCorrespondenceEquiv
      (StarAlgCorrespondence.identityLift.{u₂, u₁} B) (relTensor E.backward E.forward) :=
  E.1.2.2.1

@[reducible] def counit {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B]
    (E : CorrespondenceMoritaEquivalence A B) :
    StarAlgCorrespondenceEquiv
      (relTensor E.forward E.backward) (StarAlgCorrespondence.identityLift.{u₁, u₂} A) :=
  E.1.2.2.2

theorem triangle_left {A : Type u₁} {B : Type u₂}
    [Ring A] [Algebra ℂ A] [StarRing A] [Ring B] [Algebra ℂ B] [StarRing B]
    (E : CorrespondenceMoritaEquivalence A B)
    (x : (relTensor E.forward (StarAlgCorrespondence.identityLift.{u₂, u₁} B)).H) :
    relTensorLeftLiftContraction E.forward
      ((StarAlgCorrespondenceEquiv.whiskerRight E.counit E.forward).toHom
        ((relTensor_assoc E.forward E.backward E.forward).invHom
          ((StarAlgCorrespondenceEquiv.whiskerLeft E.forward E.unit).toHom x))) =
    relTensorRightLiftContraction E.forward x :=
  E.2 x

end CorrespondenceMoritaEquivalence

section MoritaToMathlib

variable {A : Type u₁} {B : Type u₂}
variable [Ring A] [Algebra ℂ A] [StarRing A]
variable [Ring B] [Algebra ℂ B] [StarRing B]

/-- Balancing submodule over a (possibly noncommutative) ring `A` inside `N.H ⊗[ℤ] X`. -/
def AlgRelTensorSubmodule
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    Submodule ℤ (N.H ⊗[ℤ] X) :=
  Submodule.span ℤ { z | ∃ (n : N.H) (a : A) (x : X),
    z = N.rAct n a ⊗ₜ[ℤ] x - n ⊗ₜ[ℤ] (a • x) }

/-- Balanced relative tensor product `N ⊗_A X` of a `B`-`A`-correspondence `N` with a
left `A`-module `X`, staying in universe `max u₁ u₂`. -/
@[reducible] def AlgRelTensor
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] : Type (max u₁ u₂) :=
  (N.H ⊗[ℤ] X) ⧸ AlgRelTensorSubmodule N X

/-- Elementary tensor `n ⊗ₜ[A] x` in `N ⊗_A X`. -/
def algRtmul
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (n : N.H) (x : X) : AlgRelTensor N X :=
  Submodule.Quotient.mk (n ⊗ₜ[ℤ] x)

theorem algRtmul_balanced
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (n : N.H) (a : A) (x : X) :
    algRtmul N X (N.rAct n a) x = algRtmul N X n (a • x) := by
  apply (Submodule.Quotient.eq (AlgRelTensorSubmodule N X)).mpr
  exact Submodule.subset_span ⟨n, a, x, rfl⟩

/-- Universal property of `N ⊗_A X` as a `ℤ`-linear quotient. -/
def AlgRelTensor.lift
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (M : Type*) [AddCommGroup M]
    (f : N.H →ₗ[ℤ] X →ₗ[ℤ] M)
    (hf : ∀ n a x, f (N.rAct n a) x = f n (a • x)) :
    AlgRelTensor N X →ₗ[ℤ] M :=
  (AlgRelTensorSubmodule N X).liftQ
    ((TensorProduct.lift f).toAddMonoidHom.toIntLinearMap) (by
      rw [AlgRelTensorSubmodule, Submodule.span_le]
      rintro z ⟨n, a, x, rfl⟩
      exact LinearMap.mem_ker.mpr (by
        change TensorProduct.lift f (N.rAct n a ⊗ₜ[ℤ] x - n ⊗ₜ[ℤ] (a • x)) = 0
        rw [map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hf n a x, sub_self]))

@[simp] theorem AlgRelTensor.lift_algRtmul
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (M : Type*) [AddCommGroup M]
    (f : N.H →ₗ[ℤ] X →ₗ[ℤ] M)
    (hf : ∀ n a x, f (N.rAct n a) x = f n (a • x))
    (n : N.H) (x : X) :
    AlgRelTensor.lift N X M f hf (algRtmul N X n x) = f n x := by
  rw [algRtmul, AlgRelTensor.lift, Submodule.liftQ_apply]
  exact TensorProduct.lift.tmul n x

theorem AlgRelTensor.ext
    {N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A}
    {X : Type (max u₁ u₂)} [AddCommGroup X] [Module A X]
    {M : Type*} [AddCommGroup M]
    {g₁ g₂ : AlgRelTensor N X →ₗ[ℤ] M}
    (h : ∀ n x, g₁ (algRtmul N X n x) = g₂ (algRtmul N X n x)) :
    g₁ = g₂ := by
  refine LinearMap.ext fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul n x => exact h n x
    | add u v hu hv =>
      simp only [Submodule.Quotient.mk_add, map_add]
      rw [hu, hv]

/-- Left `B`-action on `N ⊗_A X`. -/
def algRelTensorLeftAct
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (b : B) : AlgRelTensor N X →ₗ[ℤ] AlgRelTensor N X :=
  AlgRelTensor.lift N X (AlgRelTensor N X)
    (((TensorProduct.mk ℤ N.H X).compr₂ (AlgRelTensorSubmodule N X).mkQ).comp
      (N.lAction b).toAddMonoidHom.toIntLinearMap)
    (fun n a x => by
      dsimp
      change algRtmul N X (N.lAct b (N.rAct n a)) x = algRtmul N X (N.lAct b n) (a • x)
      rw [N.lAct_rAct]
      exact algRtmul_balanced N X (N.lAct b n) a x)

@[simp] theorem algRelTensorLeftAct_algRtmul
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (b : B) (n : N.H) (x : X) :
    algRelTensorLeftAct N X b (algRtmul N X n x) = algRtmul N X (N.lAct b n) x := by
  rw [algRelTensorLeftAct, AlgRelTensor.lift_algRtmul]
  rfl

instance instModuleAlgRelTensor
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    Module B (AlgRelTensor N X) where
  smul b z := algRelTensorLeftAct N X b z
  one_smul z := by
    change (algRelTensorLeftAct N X 1) z = (LinearMap.id (R := ℤ) (M := AlgRelTensor N X)) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    simp [N.lAct_one]
  mul_smul b₁ b₂ z := by
    change (algRelTensorLeftAct N X (b₁ * b₂)) z =
      ((algRelTensorLeftAct N X b₁).comp (algRelTensorLeftAct N X b₂)) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    simp [N.lAct_mul]
  smul_zero b := map_zero _
  smul_add b z₁ z₂ := map_add _ z₁ z₂
  add_smul b₁ b₂ z := by
    change (algRelTensorLeftAct N X (b₁ + b₂)) z =
      (algRelTensorLeftAct N X b₁ + algRelTensorLeftAct N X b₂) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    rw [LinearMap.add_apply, algRelTensorLeftAct_algRtmul, algRelTensorLeftAct_algRtmul,
      algRelTensorLeftAct_algRtmul, N.lAct_add]
    simp only [algRtmul, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
  zero_smul z := by
    change (algRelTensorLeftAct N X 0) z = (0 : AlgRelTensor N X →ₗ[ℤ] AlgRelTensor N X) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    rw [LinearMap.zero_apply, algRelTensorLeftAct_algRtmul, N.lAct_zero]
    simp only [algRtmul, TensorProduct.zero_tmul, Submodule.Quotient.mk_zero]

@[simp] theorem algRtmul_smul_left
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (b : B) (n : N.H) (x : X) :
    b • algRtmul N X n x = algRtmul N X (N.lAct b n) x :=
  algRelTensorLeftAct_algRtmul N X b n x

private def algRelTensorMapℤ
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    {X Y : Type (max u₁ u₂)} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) :
    AlgRelTensor N X →ₗ[ℤ] AlgRelTensor N Y :=
  AlgRelTensor.lift N X (AlgRelTensor N Y)
    (((TensorProduct.mk ℤ N.H Y).compr₂ (AlgRelTensorSubmodule N Y).mkQ).compl₂
      f.toAddMonoidHom.toIntLinearMap)
    (fun n a x => by
      dsimp
      change algRtmul N Y (N.rAct n a) (f x) = algRtmul N Y n (f (a • x))
      rw [f.map_smul]
      exact algRtmul_balanced N Y n a (f x))

@[simp] private theorem algRelTensorMapℤ_algRtmul
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    {X Y : Type (max u₁ u₂)} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) (n : N.H) (x : X) :
    algRelTensorMapℤ N f (algRtmul N X n x) = algRtmul N Y n (f x) := by
  rw [algRelTensorMapℤ, AlgRelTensor.lift_algRtmul]
  rfl

/-- Induced `B`-linear map `N ⊗_A X →ₗ[B] N ⊗_A Y` from `f : X →ₗ[A] Y`. -/
def AlgRelTensor.map
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    {X Y : Type (max u₁ u₂)} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) :
    AlgRelTensor N X →ₗ[B] AlgRelTensor N Y where
  toFun := algRelTensorMapℤ N f
  map_add' z₁ z₂ := map_add _ z₁ z₂
  map_smul' b z := by
    dsimp [RingHom.id_apply]
    change algRelTensorMapℤ N f (b • z) = algRelTensorLeftAct N Y b (algRelTensorMapℤ N f z)
    induction z using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.inductionOn with
      | tmul n x =>
        change algRelTensorMapℤ N f (b • algRtmul N X n x) =
          algRelTensorLeftAct N Y b (algRelTensorMapℤ N f (algRtmul N X n x))
        rw [algRtmul_smul_left, algRelTensorMapℤ_algRtmul, algRelTensorMapℤ_algRtmul,
          algRelTensorLeftAct_algRtmul]
      | add u v hu hv =>
        simp only [Submodule.Quotient.mk_add, smul_add, map_add] at hu hv ⊢
        rw [hu, hv]

@[simp] theorem AlgRelTensor.map_algRtmul
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    {X Y : Type (max u₁ u₂)} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (f : X →ₗ[A] Y) (n : N.H) (x : X) :
    AlgRelTensor.map N f (algRtmul N X n x) = algRtmul N Y n (f x) :=
  algRelTensorMapℤ_algRtmul N f n x

/-- Functor `ModuleCat A ⥤ ModuleCat B` given by tensoring on the left with `N`. -/
def correspondenceTensorFunctor
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A) :
    ModuleCat.{max u₁ u₂} A ⥤ ModuleCat.{max u₁ u₂} B where
  obj X := ModuleCat.of B (AlgRelTensor N X)
  map f := ModuleCat.ofHom (AlgRelTensor.map N f.hom)
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun z => by
    change ((AlgRelTensor.map N (ModuleCat.Hom.hom (𝟙 X))).toAddMonoidHom.toIntLinearMap) z =
      (LinearMap.id : AlgRelTensor N X →ₗ[ℤ] AlgRelTensor N X) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    simp [ModuleCat.hom_id])
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun z => by
    change ((AlgRelTensor.map N (ModuleCat.Hom.hom (f ≫ g))).toAddMonoidHom.toIntLinearMap) z =
      (((AlgRelTensor.map N g.hom).toAddMonoidHom.toIntLinearMap).comp
        ((AlgRelTensor.map N f.hom).toAddMonoidHom.toIntLinearMap)) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    simp [ModuleCat.hom_comp])

instance instLinearCorrespondenceTensorFunctor
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A) :
    (correspondenceTensorFunctor N).Linear ℂ where
  map_smul {X Y} f c := ModuleCat.hom_ext (LinearMap.ext fun z => by
    change ((AlgRelTensor.map N (c • f).hom).toAddMonoidHom.toIntLinearMap) z =
      (((c • (correspondenceTensorFunctor N).map f).hom).toAddMonoidHom.toIntLinearMap) z
    congr 1
    apply AlgRelTensor.ext
    intro n x
    change AlgRelTensor.map N (c • f).hom (algRtmul N X n x) =
      ((c • (correspondenceTensorFunctor N).map f).hom) (algRtmul N X n x)
    rw [AlgRelTensor.map_algRtmul]
    change algRtmul N Y n (algebraMap ℂ A c • f.hom x) =
      algebraMap ℂ B c • ((correspondenceTensorFunctor N).map f).hom (algRtmul N X n x)
    have hmap : ((correspondenceTensorFunctor N).map f).hom (algRtmul N X n x) =
        algRtmul N Y n (f.hom x) := AlgRelTensor.map_algRtmul N f.hom n x
    rw [hmap, ← algRtmul_balanced]
    change algRtmul N Y (N.rAct n (algebraMap ℂ A c)) (f.hom x) =
      algRelTensorLeftAct N Y (algebraMap ℂ B c) (algRtmul N Y n (f.hom x))
    rw [algRelTensorLeftAct_algRtmul]
    have hR : N.rAct n (algebraMap ℂ A c) = c • n := by
      change (N.rAction (MulOpposite.op (algebraMap ℂ A c))) n = c • n
      have hc : (MulOpposite.op (algebraMap ℂ A c)) = algebraMap ℂ Aᵐᵒᵖ c := rfl
      rw [hc, AlgHom.commutes]
      rfl
    have hL : N.lAct (algebraMap ℂ B c) n = c • n := by
      change (N.lAction (algebraMap ℂ B c)) n = c • n
      rw [AlgHom.commutes]
      rfl
    rw [hR, hL])

private def algRelTensorEvalAux
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (m : M.H) : AlgRelTensor N X →ₗ[ℤ] X :=
  AlgRelTensor.lift N X X
    (LinearMap.mk₂ ℤ (fun n x => downId (ε.toHom (rtmul M N m n)) • x)
      (fun n₁ n₂ x => by
        change downId (ε.toHom.toLinearMap (rtmul M N m (n₁ + n₂))) • x = _
        rw [rtmul_add_right, ε.toHom.toLinearMap.map_add, downId_add]
        exact add_smul _ _ _)
      (fun k n x => by
        change downId (ε.toHom.toLinearMap (rtmul M N m (k • n))) • x =
          k • (downId (ε.toHom.toLinearMap (rtmul M N m n)) • x)
        have htmul : rtmul M N m (k • n) = k • rtmul M N m n :=
          map_zsmul (rtmul M N m) k n
        rw [htmul, map_zsmul (ε.toHom.toLinearMap) k (rtmul M N m n), downId_zsmul]
        exact smul_assoc k (downId (ε.toHom.toLinearMap (rtmul M N m n))) x)
      (fun n x₁ x₂ => smul_add _ x₁ x₂)
      (fun k n x => by rw [smul_comm]))
    (fun n a x => by
      dsimp
      change downId (ε.toHom.toLinearMap (rtmul M N m (N.rAct n a))) • x =
        downId (ε.toHom.toLinearMap (rtmul M N m n)) • (a • x)
      have hr : rtmul M N m (N.rAct n a) = (relTensor M N).rAct (rtmul M N m n) a :=
        (relTensor_rAct_rtmul M N m n a).symm
      rw [hr, ε.toHom.map_rAct', downId_rAct, mul_smul])

private theorem algRelTensorEvalAux_rtmul
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (m : M.H) (n : N.H) (x : X) :
    algRelTensorEvalAux M N ε X m (algRtmul N X n x) =
      downId (ε.toHom (rtmul M N m n)) • x := by
  rw [algRelTensorEvalAux, AlgRelTensor.lift_algRtmul]
  rfl

private theorem algRelTensorEvalAux_rAct
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (m : M.H) (b : B) (z : AlgRelTensor N X) :
    algRelTensorEvalAux M N ε X (M.rAct m b) z =
      algRelTensorEvalAux M N ε X m (b • z) := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul n x =>
      change algRelTensorEvalAux M N ε X (M.rAct m b) (algRtmul N X n x) =
        algRelTensorEvalAux M N ε X m (b • algRtmul N X n x)
      rw [algRtmul_smul_left, algRelTensorEvalAux_rtmul, algRelTensorEvalAux_rtmul,
        rtmul_balanced M N m b n]
    | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, smul_add, map_add, map_add, hu, hv]

private def algRelTensorEvalAuxMap
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    M.H →ₗ[ℤ] (AlgRelTensor N X →ₗ[ℤ] X) where
  toFun m := algRelTensorEvalAux M N ε X m
  map_add' m₁ m₂ := AlgRelTensor.ext fun n x => by
    rw [LinearMap.add_apply, algRelTensorEvalAux_rtmul, algRelTensorEvalAux_rtmul,
      algRelTensorEvalAux_rtmul, rtmul_add_left]
    change downId (ε.toHom.toLinearMap (rtmul M N m₁ n + rtmul M N m₂ n)) • x = _
    rw [ε.toHom.toLinearMap.map_add, downId_add]
    exact add_smul _ _ _
  map_smul' k m := AlgRelTensor.ext fun n x => by
    rw [LinearMap.smul_apply, algRelTensorEvalAux_rtmul, algRelTensorEvalAux_rtmul]
    have htmul : rtmul M N (k • m) n = k • rtmul M N m n :=
      map_zsmul ((rtmul M N).flip n) k m
    rw [htmul]
    change downId (ε.toHom.toLinearMap (k • rtmul M N m n)) • x =
      k • (downId (ε.toHom.toLinearMap (rtmul M N m n)) • x)
    rw [map_zsmul (ε.toHom.toLinearMap) k (rtmul M N m n), downId_zsmul]
    exact smul_assoc k (downId (ε.toHom.toLinearMap (rtmul M N m n))) x

private theorem algRelTensorEvalAuxMap_rAct
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (m : M.H) (b : B) (z : AlgRelTensor N X) :
    (algRelTensorEvalAuxMap M N ε X (M.rAct m b)) z =
      (algRelTensorEvalAuxMap M N ε X m) (b • z) :=
  algRelTensorEvalAux_rAct M N ε X m b z

private theorem algRelTensorEval_smul_aux
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (a : A) (m : M.H) (z : AlgRelTensor N X) :
    algRelTensorEvalAux M N ε X (M.lAct a m) z =
      a • algRelTensorEvalAux M N ε X m z := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul n x =>
      change algRelTensorEvalAux M N ε X (M.lAct a m) (algRtmul N X n x) =
        a • algRelTensorEvalAux M N ε X m (algRtmul N X n x)
      rw [algRelTensorEvalAux_rtmul, algRelTensorEvalAux_rtmul]
      change downId (ε.toHom.toLinearMap (rtmul M N (M.lAct a m) n)) • x =
        a • (downId (ε.toHom.toLinearMap (rtmul M N m n)) • x)
      have hl : rtmul M N (M.lAct a m) n = (relTensor M N).lAct a (rtmul M N m n) :=
        (relTensor_lAct_rtmul M N a m n).symm
      rw [hl, ε.toHom.map_lAct', downId_lAct, mul_smul]
    | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, smul_add, hu, hv]

private def algRelTensorEvalFun
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    AlgRelTensor M (AlgRelTensor N X) →ₗ[ℤ] X :=
  AlgRelTensor.lift M (AlgRelTensor N X) X
    (algRelTensorEvalAuxMap M N ε X)
    (algRelTensorEvalAuxMap_rAct M N ε X)

private theorem algRelTensorEvalFun_rtmul
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (m : M.H) (z : AlgRelTensor N X) :
    algRelTensorEvalFun M N ε X (algRtmul M (AlgRelTensor N X) m z) =
      algRelTensorEvalAux M N ε X m z := by
  rw [algRelTensorEvalFun, AlgRelTensor.lift_algRtmul]
  rfl

private def algRelTensorEval
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    AlgRelTensor M (AlgRelTensor N X) →ₗ[A] X where
  toFun := algRelTensorEvalFun M N ε X
  map_add' w₁ w₂ := map_add _ w₁ w₂
  map_smul' a w := by
    dsimp [RingHom.id_apply]
    induction w using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.inductionOn with
      | tmul m z =>
        change algRelTensorEvalFun M N ε X (a • algRtmul M (AlgRelTensor N X) m z) =
          a • algRelTensorEvalFun M N ε X (algRtmul M (AlgRelTensor N X) m z)
        rw [algRtmul_smul_left, algRelTensorEvalFun_rtmul, algRelTensorEvalFun_rtmul]
        exact algRelTensorEval_smul_aux M N ε X a m z
      | add u v hu hv =>
        rw [Submodule.Quotient.mk_add, smul_add, map_add, map_add, smul_add, hu, hv]

private theorem algRelTensorEval_rtmul
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (m : M.H) (z : AlgRelTensor N X) :
    algRelTensorEval M N ε X (algRtmul M (AlgRelTensor N X) m z) =
      algRelTensorEvalAux M N ε X m z :=
  algRelTensorEvalFun_rtmul M N ε X m z

@[reducible] private def algRelTensorComplexModule
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    Module ℂ (AlgRelTensor M (AlgRelTensor N X)) :=
  Module.compHom (AlgRelTensor M (AlgRelTensor N X)) (algebraMap ℂ A)

private theorem algRtmul_add_right_M
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module B X]
    (m : M.H) (x₁ x₂ : X) :
    algRtmul M X m (x₁ + x₂) = algRtmul M X m x₁ + algRtmul M X m x₂ := by
  simp only [algRtmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]

private def algRelTensorPushMNBilin
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) :
    letI : Module ℂ (AlgRelTensor M (AlgRelTensor N X)) := algRelTensorComplexModule M N X
    M.H →ₗ[ℂ] N.H →ₗ[ℂ] AlgRelTensor M (AlgRelTensor N X) :=
  letI : Module ℂ (AlgRelTensor M (AlgRelTensor N X)) := algRelTensorComplexModule M N X
  LinearMap.mk₂ ℂ (fun m n => algRtmul M (AlgRelTensor N X) m (algRtmul N X n x))
    (fun m₁ m₂ n => by
      simp only [algRtmul, TensorProduct.add_tmul, Submodule.Quotient.mk_add])
    (fun c m n => by
      have hm : c • m = M.lAct (algebraMap ℂ A c) m := by
        change c • m = (M.lAction (algebraMap ℂ A c)) m
        rw [AlgHom.commutes]
        rfl
      rw [hm, ← algRtmul_smul_left]
      rfl)
    (fun m n₁ n₂ => by
      have hN : algRtmul N X (n₁ + n₂) x = algRtmul N X n₁ x + algRtmul N X n₂ x := by
        simp only [algRtmul, TensorProduct.add_tmul, Submodule.Quotient.mk_add]
      rw [hN, algRtmul_add_right_M M (AlgRelTensor N X) m])
    (fun c m n => by
      have hn : c • n = N.lAct (algebraMap ℂ B c) n := by
        change c • n = (N.lAction (algebraMap ℂ B c)) n
        rw [AlgHom.commutes]
        rfl
      have hm : c • m = M.rAct m (algebraMap ℂ B c) := by
        change c • m = (M.rAction (MulOpposite.op (algebraMap ℂ B c))) m
        have hc : MulOpposite.op (algebraMap ℂ B c) = algebraMap ℂ Bᵐᵒᵖ c := rfl
        rw [hc, AlgHom.commutes]
        rfl
      rw [hn, ← algRtmul_smul_left, ← algRtmul_balanced, ← hm]
      have hmL : M.lAct (algebraMap ℂ A c) m = c • m := by
        change (M.lAction (algebraMap ℂ A c)) m = c • m
        rw [AlgHom.commutes]
        rfl
      rw [← hmL, ← algRtmul_smul_left]
      rfl)

private def algRelTensorPushMNCoe
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) :
    letI : Module ℂ (AlgRelTensor M (AlgRelTensor N X)) := algRelTensorComplexModule M N X
    (relTensor M N).H →ₗ[ℂ] AlgRelTensor M (AlgRelTensor N X) :=
  letI : Module ℂ (AlgRelTensor M (AlgRelTensor N X)) := algRelTensorComplexModule M N X
  RelativeTensor.lift
    (algRelTensorPushMNBilin M N X x)
    (fun m b n => by
      change algRtmul M (AlgRelTensor N X) (M.rAct m b) (algRtmul N X n x) =
        algRtmul M (AlgRelTensor N X) m (algRtmul N X (N.lAct b n) x)
      rw [algRtmul_balanced, algRtmul_smul_left])

private def algRelTensorPushMN
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) : (relTensor M N).H →ₗ[ℤ] AlgRelTensor M (AlgRelTensor N X) :=
  letI : Module ℂ (AlgRelTensor M (AlgRelTensor N X)) := algRelTensorComplexModule M N X
  (algRelTensorPushMNCoe M N X x).toAddMonoidHom.toIntLinearMap

private theorem algRelTensorPushMN_rtmul
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) (m : M.H) (n : N.H) :
    algRelTensorPushMN M N X x (rtmul M N m n) =
      algRtmul M (AlgRelTensor N X) m (algRtmul N X n x) := by
  let _ : Module ℂ (AlgRelTensor M (AlgRelTensor N X)) := algRelTensorComplexModule M N X
  change algRelTensorPushMNCoe M N X x (rtmul M N m n) = _
  rw [algRelTensorPushMNCoe, RelativeTensor.lift_rtmul]
  rfl

private theorem algRelTensorPushMN_add
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x₁ x₂ : X) (z : (relTensor M N).H) :
    algRelTensorPushMN M N X (x₁ + x₂) z =
      algRelTensorPushMN M N X x₁ z + algRelTensorPushMN M N X x₂ z := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      change algRelTensorPushMN M N X (x₁ + x₂) (rtmul M N m n) =
        algRelTensorPushMN M N X x₁ (rtmul M N m n) +
          algRelTensorPushMN M N X x₂ (rtmul M N m n)
      have hN : algRtmul N X n (x₁ + x₂) = algRtmul N X n x₁ + algRtmul N X n x₂ := by
        simp only [algRtmul, TensorProduct.tmul_add, Submodule.Quotient.mk_add]
      rw [algRelTensorPushMN_rtmul, algRelTensorPushMN_rtmul, algRelTensorPushMN_rtmul,
        hN, algRtmul_add_right_M M (AlgRelTensor N X) m]
    | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hu, hv, add_add_add_comm]

private theorem algRelTensorPushMN_rAct
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) (a : A) (z : (relTensor M N).H) :
    algRelTensorPushMN M N X (a • x) z =
      algRelTensorPushMN M N X x ((relTensor M N).rAct z a) := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      change algRelTensorPushMN M N X (a • x) (rtmul M N m n) =
        algRelTensorPushMN M N X x ((relTensor M N).rAct (rtmul M N m n) a)
      rw [relTensor_rAct_rtmul, algRelTensorPushMN_rtmul, algRelTensorPushMN_rtmul,
        algRtmul_balanced]
    | add u v hu hv =>
      have hr : (relTensor M N).rAct (Submodule.Quotient.mk u + Submodule.Quotient.mk v) a =
          (relTensor M N).rAct (Submodule.Quotient.mk u) a +
            (relTensor M N).rAct (Submodule.Quotient.mk v) a :=
        ((relTensor M N).rAction (MulOpposite.op a)).map_add _ _
      rw [Submodule.Quotient.mk_add, hr, map_add, map_add, hu, hv]

private theorem algRelTensorPushMN_lAct
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) (a : A) (z : (relTensor M N).H) :
    a • algRelTensorPushMN M N X x z =
      algRelTensorPushMN M N X x ((relTensor M N).lAct a z) := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      change a • algRelTensorPushMN M N X x (rtmul M N m n) =
        algRelTensorPushMN M N X x ((relTensor M N).lAct a (rtmul M N m n))
      rw [relTensor_lAct_rtmul, algRelTensorPushMN_rtmul, algRelTensorPushMN_rtmul,
        algRtmul_smul_left]
    | add u v hu hv =>
      have hl : (relTensor M N).lAct a (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
          (relTensor M N).lAct a (Submodule.Quotient.mk u) +
            (relTensor M N).lAct a (Submodule.Quotient.mk v) :=
        ((relTensor M N).lAction a).map_add _ _
      rw [Submodule.Quotient.mk_add, hl, map_add, map_add, smul_add, hu, hv]

private theorem algRelTensorEval_pushMN
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X]
    (x : X) (z : (relTensor M N).H) :
    algRelTensorEval M N ε X (algRelTensorPushMN M N X x z) =
      downId (ε.toHom z) • x := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      change algRelTensorEval M N ε X (algRelTensorPushMN M N X x (rtmul M N m n)) =
        downId (ε.toHom (rtmul M N m n)) • x
      rw [algRelTensorPushMN_rtmul]
      rw [algRelTensorEval_rtmul]
      exact algRelTensorEvalAux_rtmul M N ε X m n x
    | add u v hu hv =>
      have hε : ε.toHom (Submodule.Quotient.mk u + Submodule.Quotient.mk v) =
          ε.toHom (Submodule.Quotient.mk u) + ε.toHom (Submodule.Quotient.mk v) :=
        ε.toHom.toLinearMap.map_add _ _
      rw [Submodule.Quotient.mk_add, map_add, map_add, hε, downId_add, hu, hv]
      exact (add_smul _ _ _).symm

/-- Canonical left-`A`-module equivalence `(M ⊗_B (N ⊗_A X)) ≃ₗ[A] X` induced by any
bimodule equivalence `ε : M ⊗_B N ≃ identityLift A`. -/
def algRelTensorPairEquiv
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    (X : Type (max u₁ u₂)) [AddCommGroup X] [Module A X] :
    AlgRelTensor M (AlgRelTensor N X) ≃ₗ[A] X where
  toLinearMap := algRelTensorEval M N ε X
  invFun x := algRelTensorPushMN M N X x (ε.invHom (upId 1))
  left_inv w := by
    change algRelTensorPushMN M N X (algRelTensorEval M N ε X w) (ε.invHom (upId 1)) = w
    induction w using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.inductionOn with
      | tmul m z =>
        induction z using Submodule.Quotient.induction_on with
        | H t' =>
          induction t' using TensorProduct.inductionOn with
          | tmul n x =>
            change algRelTensorPushMN M N X
                (algRelTensorEval M N ε X (algRtmul M (AlgRelTensor N X) m (algRtmul N X n x)))
                (ε.invHom (upId 1)) =
              algRtmul M (AlgRelTensor N X) m (algRtmul N X n x)
            have hinv_r : (relTensor M N).rAct (ε.invHom (upId 1)) (downId (ε.toHom (rtmul M N m n))) =
                ε.invHom ((StarAlgCorrespondence.identityLift.{u₁, u₂} A).rAct (upId 1)
                  (downId (ε.toHom (rtmul M N m n)))) :=
              (ε.invHom.map_rAct' (upId 1) (downId (ε.toHom (rtmul M N m n)))).symm
            rw [algRelTensorEval_rtmul, algRelTensorEvalAux_rtmul,
              algRelTensorPushMN_rAct, hinv_r]
            have h1 : (StarAlgCorrespondence.identityLift.{u₁, u₂} A).rAct (upId 1)
                  (downId (ε.toHom (rtmul M N m n))) =
                ε.toHom (rtmul M N m n) := by
              change ULiftCarrier.mk ((1 : A) * downId (ε.toHom (rtmul M N m n))) = _
              rw [one_mul]
              rfl
            rw [h1]
            have hinv : ε.invHom (ε.toHom (rtmul M N m n)) = rtmul M N m n :=
              congrArg (fun φ : StarAlgCorrespondenceHom (relTensor M N) (relTensor M N) =>
                φ (rtmul M N m n)) ε.left_inv
            rw [hinv, algRelTensorPushMN_rtmul]
          | add u' v' hu' hv' =>
            have hM : algRtmul M (AlgRelTensor N X) m
                  (Submodule.Quotient.mk u' + Submodule.Quotient.mk v') =
                algRtmul M (AlgRelTensor N X) m (Submodule.Quotient.mk u') +
                  algRtmul M (AlgRelTensor N X) m (Submodule.Quotient.mk v') :=
              algRtmul_add_right_M M (AlgRelTensor N X) m _ _
            rw [Submodule.Quotient.mk_add]
            change algRelTensorPushMN M N X (algRelTensorEval M N ε X
                (algRtmul M (AlgRelTensor N X) m
                  (Submodule.Quotient.mk u' + Submodule.Quotient.mk v'))) (ε.invHom (upId 1)) =
              algRtmul M (AlgRelTensor N X) m
                (Submodule.Quotient.mk u' + Submodule.Quotient.mk v')
            rw [hM, map_add, algRelTensorPushMN_add]
            exact congrArg₂ (· + ·) hu' hv'
      | add u v hu hv =>
        rw [Submodule.Quotient.mk_add, map_add, algRelTensorPushMN_add]
        exact congrArg₂ (· + ·) hu hv
  right_inv x := by
    change algRelTensorEval M N ε X (algRelTensorPushMN M N X x (ε.invHom (upId 1))) = x
    rw [algRelTensorEval_pushMN]
    have hinv : ε.toHom (ε.invHom (upId 1)) = upId 1 :=
      congrArg (fun φ : StarAlgCorrespondenceHom _ _ => φ (upId 1)) ε.right_inv
    rw [hinv, downId_upId]
    exact one_smul A x

private theorem algRelTensorEval_nat
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (ε : StarAlgCorrespondenceEquiv (relTensor M N) (StarAlgCorrespondence.identityLift.{u₁, u₂} A))
    {X Y : Type (max u₁ u₂)} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (g : X →ₗ[A] Y) :
    (algRelTensorEval M N ε Y).comp (AlgRelTensor.map M (AlgRelTensor.map N g)) =
      g.comp (algRelTensorEval M N ε X) := by
  have hpt : ∀ w : AlgRelTensor M (AlgRelTensor N X),
      (algRelTensorEval M N ε Y) (AlgRelTensor.map M (AlgRelTensor.map N g) w) =
        g (algRelTensorEval M N ε X w) := by
    intro w
    induction w using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.inductionOn with
      | tmul m z =>
        induction z using Submodule.Quotient.induction_on with
        | H t' =>
          induction t' using TensorProduct.inductionOn with
          | tmul n x =>
            change algRelTensorEval M N ε Y
                (AlgRelTensor.map M (AlgRelTensor.map N g)
                  (algRtmul M (AlgRelTensor N X) m (algRtmul N X n x))) =
              g (algRelTensorEval M N ε X
                  (algRtmul M (AlgRelTensor N X) m (algRtmul N X n x)))
            rw [AlgRelTensor.map_algRtmul, AlgRelTensor.map_algRtmul,
              algRelTensorEval_rtmul, algRelTensorEval_rtmul,
              algRelTensorEvalAux_rtmul, algRelTensorEvalAux_rtmul, g.map_smul]
          | add u' v' hu' hv' =>
            have hM : algRtmul M (AlgRelTensor N X) m
                  (Submodule.Quotient.mk u' + Submodule.Quotient.mk v') =
                algRtmul M (AlgRelTensor N X) m (Submodule.Quotient.mk u') +
                  algRtmul M (AlgRelTensor N X) m (Submodule.Quotient.mk v') :=
              algRtmul_add_right_M M (AlgRelTensor N X) m _ _
            rw [Submodule.Quotient.mk_add]
            change algRelTensorEval M N ε Y
                (AlgRelTensor.map M (AlgRelTensor.map N g)
                  (algRtmul M (AlgRelTensor N X) m
                    (Submodule.Quotient.mk u' + Submodule.Quotient.mk v'))) =
              g (algRelTensorEval M N ε X
                  (algRtmul M (AlgRelTensor N X) m
                    (Submodule.Quotient.mk u' + Submodule.Quotient.mk v')))
            rw [hM, map_add, map_add, map_add, map_add]
            exact congrArg₂ (· + ·) hu' hv'
      | add u v hu hv =>
        rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, hu, hv]
  exact LinearMap.ext hpt

/-- Every invertible correspondence `E : CorrespondenceMoritaEquivalence A B` induces a
genuine Mathlib `MoritaEquivalence ℂ A B`. -/
def CorrespondenceMoritaEquivalence.toMathlibMoritaEquivalence
    (E : CorrespondenceMoritaEquivalence A B) :
    MoritaEquivalence ℂ A B where
  eqv := CategoryTheory.Equivalence.mk
    (correspondenceTensorFunctor E.backward)
    (correspondenceTensorFunctor E.forward)
    (NatIso.ofComponents
      (fun X => (algRelTensorPairEquiv E.forward E.backward E.counit X).symm.toModuleIso)
      (fun {X Y} f => ModuleCat.hom_ext (LinearMap.ext fun x => by
        dsimp [LinearEquiv.toModuleIso, correspondenceTensorFunctor]
        change algRelTensorPushMN E.forward E.backward Y (f.hom x) (E.counit.invHom (upId 1)) =
          AlgRelTensor.map E.forward (AlgRelTensor.map E.backward f.hom)
            (algRelTensorPushMN E.forward E.backward X x (E.counit.invHom (upId 1)))
        have hnat : ∀ z : (relTensor E.forward E.backward).H,
            algRelTensorPushMN E.forward E.backward Y (f.hom x) z =
              AlgRelTensor.map E.forward (AlgRelTensor.map E.backward f.hom)
                (algRelTensorPushMN E.forward E.backward X x z) := by
          intro z
          induction z using Submodule.Quotient.induction_on with
          | H t =>
            induction t using TensorProduct.inductionOn with
            | tmul m n =>
              change algRelTensorPushMN E.forward E.backward Y (f.hom x)
                  (rtmul E.forward E.backward m n) =
                AlgRelTensor.map E.forward (AlgRelTensor.map E.backward f.hom)
                  (algRelTensorPushMN E.forward E.backward X x (rtmul E.forward E.backward m n))
              rw [algRelTensorPushMN_rtmul, algRelTensorPushMN_rtmul,
                AlgRelTensor.map_algRtmul, AlgRelTensor.map_algRtmul]
            | add u v hu hv =>
              rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, hu, hv]
        exact hnat (E.counit.invHom (upId 1)))))
    (NatIso.ofComponents
      (fun Y => (algRelTensorPairEquiv E.backward E.forward E.unit.symm Y).toModuleIso)
      (fun {Y₁ Y₂} g => ModuleCat.hom_ext (by
        dsimp [correspondenceTensorFunctor, LinearEquiv.toModuleIso]
        exact algRelTensorEval_nat E.backward E.forward E.unit.symm g.hom)))
  linear := instLinearCorrespondenceTensorFunctor E.backward

end MoritaToMathlib

/-! ### 5.2 Concrete Matrix Morita Correspondence & Bridge to `Cl11MoritaNeutralStabilization` -/

section MatrixMorita

/-- Column-vector `M_n(ℂ)`-`ℂ` correspondence `ℂ^n` with left matrix multiplication and right
scalar multiplication. -/
def matColCorr (n : ℕ) : StarAlgCorrespondence.{0, 0, 0} (Matrix (Fin n) (Fin n) ℂ) ℂ :=
  StarAlgCorrespondence.mk (Fin n → ℂ)
    { toFun := fun M =>
        { toFun := fun v => Matrix.mulVec M v
          map_add' := fun v₁ v₂ => Matrix.mulVec_add M v₁ v₂
          map_smul' := fun c v => Matrix.mulVec_smul M c v }
      map_one' := LinearMap.ext fun v => Matrix.one_mulVec v
      map_mul' := fun M₁ M₂ => LinearMap.ext fun v => (Matrix.mulVec_mulVec v M₁ M₂).symm
      map_zero' := LinearMap.ext fun v => Matrix.zero_mulVec v
      map_add' := fun M₁ M₂ => LinearMap.ext fun v => Matrix.add_mulVec M₁ M₂ v
      commutes' := fun c => LinearMap.ext fun v => funext fun i => by
        change Matrix.mulVec (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c) v i = c • v i
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        rfl }
    { toFun := fun c => c.unop • LinearMap.id
      map_one' := LinearMap.ext fun v => one_smul ℂ v
      map_mul' := fun c₁ c₂ => LinearMap.ext fun v => funext fun i => by
        change (c₁ * c₂).unop • v i = c₁.unop • (c₂.unop • v i)
        change (c₂.unop * c₁.unop) * v i = c₁.unop * (c₂.unop * v i)
        ring
      map_zero' := LinearMap.ext fun v => zero_smul ℂ v
      map_add' := fun c₁ c₂ => LinearMap.ext fun v => add_smul c₁.unop c₂.unop v
      commutes' := fun c => LinearMap.ext fun v => rfl }
    (fun M c => LinearMap.ext fun v => funext fun i => by
      change Matrix.mulVec M (c • v) i = c • Matrix.mulVec M v i
      rw [Matrix.mulVec_smul]
      rfl)

/-- Row-vector `ℂ`-`M_n(ℂ)` correspondence `ℂ^n` with left scalar multiplication and right
matrix multiplication `Matrix.vecMul w M`. -/
def matRowCorr (n : ℕ) : StarAlgCorrespondence.{0, 0, 0} ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  StarAlgCorrespondence.mk (Fin n → ℂ)
    { toFun := fun c => c • LinearMap.id
      map_one' := LinearMap.ext fun w => one_smul ℂ w
      map_mul' := fun c₁ c₂ => LinearMap.ext fun w => mul_smul c₁ c₂ w
      map_zero' := LinearMap.ext fun w => zero_smul ℂ w
      map_add' := fun c₁ c₂ => LinearMap.ext fun w => add_smul c₁ c₂ w
      commutes' := fun c => LinearMap.ext fun w => rfl }
    { toFun := fun M =>
        { toFun := fun w => Matrix.vecMul w M.unop
          map_add' := fun w₁ w₂ => by
            ext i
            simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            ext i
            simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
      map_one' := LinearMap.ext fun w => Matrix.vecMul_one w
      map_mul' := fun M₁ M₂ => LinearMap.ext fun w => funext fun i => by
        change Matrix.vecMul w (M₂.unop * M₁.unop) i =
          Matrix.vecMul (Matrix.vecMul w M₂.unop) M₁.unop i
        rw [Matrix.vecMul_vecMul]
      map_zero' := LinearMap.ext fun w => Matrix.vecMul_zero w
      map_add' := fun M₁ M₂ => LinearMap.ext fun w => by
        ext i
        simp [Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib]
      commutes' := fun c => LinearMap.ext fun w => funext fun i => by
        change Matrix.vecMul w (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c) i = c • w i
        rw [Algebra.algebraMap_eq_smul_one, Matrix.vecMul_smul, Matrix.vecMul_one]
        rfl }
    (fun c M => LinearMap.ext fun w => funext fun i => by
      change c • Matrix.vecMul w M i = Matrix.vecMul (c • w) M i
      rw [Matrix.smul_vecMul]
      rfl)

private def matRowUnitElem (n : ℕ) [NeZero n] : Fin n → ℂ := Pi.single 0 1

private def matRowUnitElemR (n : ℕ) [NeZero n] : (matRowCorr n).H := matRowUnitElem n
private def matRowUnitElemC (n : ℕ) [NeZero n] : (matColCorr n).H := matRowUnitElem n
private def matRowVec {n : ℕ} (w : (matRowCorr n).H) : Fin n → ℂ := w
private def matColVec {n : ℕ} (v : (matColCorr n).H) : Fin n → ℂ := v
private def matRowSingle (n : ℕ) (i : Fin n) : (matRowCorr n).H := Pi.single i 1
private def matColSingle (n : ℕ) (i : Fin n) : (matColCorr n).H := Pi.single i 1
private def matRowToAddHom (n : ℕ) : (matRowCorr n).H →+ (Fin n → ℂ) where
  toFun := matRowVec
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem matRow_sum_single (n : ℕ) (w : (matRowCorr n).H) :
    (∑ i : Fin n, matRowVec w i • matRowSingle n i) = w := by
  refine funext fun j => ?_
  change matRowToAddHom n (∑ i : Fin n, matRowVec w i • matRowSingle n i) j = matRowVec w j
  rw [map_sum (matRowToAddHom n), Finset.sum_apply]
  have hterm : ∀ i : Fin n,
      (matRowToAddHom n (matRowVec w i • matRowSingle n i)) j =
        if i = j then matRowVec w j else 0 := by
    intro i
    change matRowVec w i * (Pi.single i (1 : ℂ) : Fin n → ℂ) j = _
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · simp
  simp_rw [hterm]
  simp

private def matUnitTo (n : ℕ) [NeZero n] :
    StarAlgCorrespondenceHom (StarAlgCorrespondence.identityLift.{0, 0} ℂ)
      (relTensor (matRowCorr n) (matColCorr n)) :=
  StarAlgCorrespondenceHom.mk
    { toFun := fun x =>
        downId x • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n)
      map_add' := fun x y => by
        change (downId x + downId y) • _ = _
        exact add_smul (downId x) (downId y) _
      map_smul' := fun c x => by
        change (c * downId x) • _ = c • (downId x • _)
        exact mul_smul c (downId x) _ }
    (fun c x => by
      have hsmL : ∀ (k : ℂ) (z : (relTensor (matRowCorr n) (matColCorr n)).H),
          (relTensor (matRowCorr n) (matColCorr n)).lAct c (k • z) =
            k • (relTensor (matRowCorr n) (matColCorr n)).lAct c z := fun k z =>
        ((relTensor (matRowCorr n) (matColCorr n)).lAction c).map_smul k z
      change (c * downId x) • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n) =
        (relTensor (matRowCorr n) (matColCorr n)).lAct c
          (downId x • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n))
      rw [hsmL, relTensor_lAct_rtmul]
      have hsm : rtmul (matRowCorr n) (matColCorr n) ((matRowCorr n).lAct c (matRowUnitElemR n)) (matRowUnitElemC n) =
          c • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n) := by
        change rtmul (matRowCorr n) (matColCorr n) (c • matRowUnitElemR n) (matRowUnitElemC n) = _
        exact map_smul ((rtmul (matRowCorr n) (matColCorr n)).flip (matRowUnitElemC n)) c _
      rw [hsm, ← mul_smul, mul_comm (downId x) c])
    (fun x c => by
      have hsmR : ∀ (k : ℂ) (z : (relTensor (matRowCorr n) (matColCorr n)).H),
          (relTensor (matRowCorr n) (matColCorr n)).rAct (k • z) c =
            k • (relTensor (matRowCorr n) (matColCorr n)).rAct z c := fun k z =>
        ((relTensor (matRowCorr n) (matColCorr n)).rAction (MulOpposite.op c)).map_smul k z
      change (downId x * c) • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n) =
        (relTensor (matRowCorr n) (matColCorr n)).rAct
          (downId x • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n)) c
      rw [hsmR, relTensor_rAct_rtmul]
      have hsm : rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) ((matColCorr n).rAct (matRowUnitElemC n) c) =
          c • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n) := by
        change rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (c • matRowUnitElemC n) = _
        exact map_smul (rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n)) c _
      rw [hsm, ← mul_smul])

private def matUnitInvFun (n : ℕ) :
    (relTensor (matRowCorr n) (matColCorr n)).H →ₗ[ℂ]
      (StarAlgCorrespondence.identityLift.{0, 0} ℂ).H :=
  RelativeTensor.lift
    (LinearMap.mk₂ ℂ (fun (w : (matRowCorr n).H) (v : (matColCorr n).H) =>
        ULiftCarrier.mk (matRowVec w ⬝ᵥ matColVec v))
      (fun w₁ w₂ v => ULiftCarrier.ext (add_dotProduct (matRowVec w₁) (matRowVec w₂) (matColVec v)))
      (fun c w v => ULiftCarrier.ext (smul_dotProduct c (matRowVec w) (matColVec v)))
      (fun w v₁ v₂ => ULiftCarrier.ext (dotProduct_add (matRowVec w) (matColVec v₁) (matColVec v₂)))
      (fun c w v => ULiftCarrier.ext (dotProduct_smul c (matRowVec w) (matColVec v))))
    (fun w M v => by
      change ULiftCarrier.mk (Matrix.vecMul (matRowVec w) M ⬝ᵥ matColVec v) =
        ULiftCarrier.mk (matRowVec w ⬝ᵥ Matrix.mulVec M (matColVec v))
      exact ULiftCarrier.ext (Matrix.dotProduct_mulVec (matRowVec w) M (matColVec v)).symm)

private theorem matUnitInvFun_rtmul (n : ℕ) (w : (matRowCorr n).H) (v : (matColCorr n).H) :
    matUnitInvFun n (rtmul (matRowCorr n) (matColCorr n) w v) =
      ULiftCarrier.mk (matRowVec w ⬝ᵥ matColVec v) := by
  rw [matUnitInvFun, RelativeTensor.lift_rtmul]
  rfl

private def matUnitInv (n : ℕ) :
    StarAlgCorrespondenceHom (relTensor (matRowCorr n) (matColCorr n))
      (StarAlgCorrespondence.identityLift.{0, 0} ℂ) :=
  StarAlgCorrespondenceHom.mk
    (matUnitInvFun n)
    (fun c z => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul w v =>
          change matUnitInvFun n ((relTensor (matRowCorr n) (matColCorr n)).lAct c
              (rtmul (matRowCorr n) (matColCorr n) w v)) =
            (StarAlgCorrespondence.identityLift.{0, 0} ℂ).lAct c
              (matUnitInvFun n (rtmul (matRowCorr n) (matColCorr n) w v))
          rw [relTensor_lAct_rtmul, matUnitInvFun_rtmul, matUnitInvFun_rtmul]
          exact ULiftCarrier.ext (smul_dotProduct c (matRowVec w) (matColVec v))
        | add p q hp hq =>
          have hl : (relTensor (matRowCorr n) (matColCorr n)).lAct c
                (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
              (relTensor (matRowCorr n) (matColCorr n)).lAct c (Submodule.Quotient.mk p) +
                (relTensor (matRowCorr n) (matColCorr n)).lAct c (Submodule.Quotient.mk q) :=
            ((relTensor (matRowCorr n) (matColCorr n)).lAction c).map_add _ _
          have hl2 : ∀ x y : (StarAlgCorrespondence.identityLift.{0, 0} ℂ).H,
              (StarAlgCorrespondence.identityLift.{0, 0} ℂ).lAct c (x + y) =
                (StarAlgCorrespondence.identityLift.{0, 0} ℂ).lAct c x +
                  (StarAlgCorrespondence.identityLift.{0, 0} ℂ).lAct c y :=
            ((StarAlgCorrespondence.identityLift.{0, 0} ℂ).lAction c).map_add
          rw [Submodule.Quotient.mk_add, hl, map_add, map_add, hl2, hp, hq])
    (fun z c => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul w v =>
          change matUnitInvFun n ((relTensor (matRowCorr n) (matColCorr n)).rAct
              (rtmul (matRowCorr n) (matColCorr n) w v) c) =
            (StarAlgCorrespondence.identityLift.{0, 0} ℂ).rAct
              (matUnitInvFun n (rtmul (matRowCorr n) (matColCorr n) w v)) c
          rw [relTensor_rAct_rtmul, matUnitInvFun_rtmul, matUnitInvFun_rtmul]
          exact ULiftCarrier.ext ((dotProduct_smul c (matRowVec w) (matColVec v)).trans (mul_comm _ _))
        | add p q hp hq =>
          have hr : (relTensor (matRowCorr n) (matColCorr n)).rAct
                (Submodule.Quotient.mk p + Submodule.Quotient.mk q) c =
              (relTensor (matRowCorr n) (matColCorr n)).rAct (Submodule.Quotient.mk p) c +
                (relTensor (matRowCorr n) (matColCorr n)).rAct (Submodule.Quotient.mk q) c :=
            ((relTensor (matRowCorr n) (matColCorr n)).rAction (MulOpposite.op c)).map_add _ _
          have hr2 : ∀ x y : (StarAlgCorrespondence.identityLift.{0, 0} ℂ).H,
              (StarAlgCorrespondence.identityLift.{0, 0} ℂ).rAct (x + y) c =
                (StarAlgCorrespondence.identityLift.{0, 0} ℂ).rAct x c +
                  (StarAlgCorrespondence.identityLift.{0, 0} ℂ).rAct y c :=
            ((StarAlgCorrespondence.identityLift.{0, 0} ℂ).rAction (MulOpposite.op c)).map_add
          rw [Submodule.Quotient.mk_add, hr, map_add, map_add, hr2, hp, hq])

private theorem rtmul_matRow_matCol_eq (n : ℕ) [NeZero n]
    (w : (matRowCorr n).H) (v : (matColCorr n).H) :
    rtmul (matRowCorr n) (matColCorr n) w v =
      (matRowVec w ⬝ᵥ matColVec v) •
        rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n) := by
  let E : Fin n → Matrix (Fin n) (Fin n) ℂ := fun i =>
    Matrix.of fun a b => if a = 0 ∧ b = i then 1 else 0
  have hw := matRow_sum_single n w
  have hrow : ∀ i : Fin n, (matRowCorr n).rAct (matRowUnitElemR n) (E i) = matRowSingle n i := by
    intro i
    refine funext fun j => ?_
    change Matrix.vecMul (matRowUnitElem n) (E i) j = (Pi.single i (1 : ℂ) : Fin n → ℂ) j
    simp only [Matrix.vecMul, dotProduct, matRowUnitElem, E, Matrix.of_apply, Pi.single_apply]
    rw [Finset.sum_eq_single 0]
    · simp [eq_comm]
    · intro a _ ha
      simp [ha]
    · intro hmem
      exact (hmem (Finset.mem_univ 0)).elim
  have hcol : ∀ i : Fin n, (matColCorr n).lAct (E i) v = matColVec v i • matRowUnitElemC n := by
    intro i
    refine funext fun a => ?_
    change Matrix.mulVec (E i) (matColVec v) a = matColVec v i * matRowUnitElem n a
    simp only [Matrix.mulVec, dotProduct, E, Matrix.of_apply, matRowUnitElem, Pi.single_apply]
    by_cases ha : a = 0
    · subst ha
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        exact (hmem (Finset.mem_univ i)).elim
    · simp [ha]
  conv_lhs => rw [← hw]
  change ((rtmul (matRowCorr n) (matColCorr n)).flip v) (∑ i : Fin n, matRowVec w i • matRowSingle n i) = _
  rw [map_sum ((rtmul (matRowCorr n) (matColCorr n)).flip v)]
  simp only [LinearMap.flip_apply, map_smul]
  have hterm : ∀ i : Fin n,
      rtmul (matRowCorr n) (matColCorr n) (matRowSingle n i) v =
        matColVec v i • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n) := by
    intro i
    rw [← hrow i, rtmul_balanced, hcol i]
    exact map_smul (rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n)) _ _
  simp only [hterm, ← mul_smul]
  rw [← Finset.sum_smul]
  rfl

private def matUnit (n : ℕ) [NeZero n] :
    StarAlgCorrespondenceEquiv (StarAlgCorrespondence.identityLift.{0, 0} ℂ)
      (relTensor (matRowCorr n) (matColCorr n)) :=
  StarAlgCorrespondenceEquiv.mk
    (matUnitTo n)
    (matUnitInv n)
    (by
      ext x
      change matUnitInvFun n
          (downId x • rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n)) = x
      rw [map_smul, matUnitInvFun_rtmul]
      have hdot : matRowVec (matRowUnitElemR n) ⬝ᵥ matColVec (matRowUnitElemC n) = 1 := by
        simp only [dotProduct, matRowVec, matColVec, matRowUnitElemR, matRowUnitElemC,
          matRowUnitElem, Pi.single_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          simp [hb]
        · intro hmem
          exact (hmem (Finset.mem_univ 0)).elim
      rw [hdot]
      exact ULiftCarrier.ext (mul_one (downId x)))
    (by
      ext z
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul w v =>
          change matUnitTo n (matUnitInvFun n (rtmul (matRowCorr n) (matColCorr n) w v)) =
            rtmul (matRowCorr n) (matColCorr n) w v
          rw [matUnitInvFun_rtmul]
          exact (rtmul_matRow_matCol_eq n w v).symm
        | add p q hp hq =>
          rw [Submodule.Quotient.mk_add]
          change (matUnitTo n) ((matUnitInv n) (Submodule.Quotient.mk p + Submodule.Quotient.mk q)) =
            Submodule.Quotient.mk p + Submodule.Quotient.mk q
          rw [(matUnitInv n).map_add, (matUnitTo n).map_add]
          exact congrArg₂ (· + ·) hp hq)

private theorem upIdM_ext {n : ℕ}
    {x y : (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H}
    (h : downId x = downId y) : x = y :=
  ULiftCarrier.ext h

private def matCounitToFun (n : ℕ) :
    (relTensor (matColCorr n) (matRowCorr n)).H →ₗ[ℂ]
      (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H :=
  RelativeTensor.lift
    (LinearMap.mk₂ ℂ (fun (v : (matColCorr n).H) (w : (matRowCorr n).H) =>
        upId (Matrix.of fun i j => matColVec v i * matRowVec w j))
      (fun v₁ v₂ w => upIdM_ext (by
        ext i j
        exact add_mul (matColVec v₁ i) (matColVec v₂ i) (matRowVec w j)))
      (fun c v w => upIdM_ext (by
        ext i j
        exact mul_assoc c (matColVec v i) (matRowVec w j)))
      (fun v w₁ w₂ => upIdM_ext (by
        ext i j
        exact mul_add (matColVec v i) (matRowVec w₁ j) (matRowVec w₂ j)))
      (fun c v w => upIdM_ext (by
        ext i j
        exact mul_left_comm (matColVec v i) c (matRowVec w j))))
    (fun v c w => upIdM_ext (by
      ext i j
      change (c * matColVec v i) * matRowVec w j = matColVec v i * (c * matRowVec w j)
      ring))

private theorem matCounitToFun_rtmul (n : ℕ) (v : (matColCorr n).H) (w : (matRowCorr n).H) :
    matCounitToFun n (rtmul (matColCorr n) (matRowCorr n) v w) =
      upId (Matrix.of fun i j => matColVec v i * matRowVec w j) := by
  rw [matCounitToFun, RelativeTensor.lift_rtmul]
  rfl

private def matCounitTo (n : ℕ) :
    StarAlgCorrespondenceHom (relTensor (matColCorr n) (matRowCorr n))
      (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)) :=
  StarAlgCorrespondenceHom.mk
    (matCounitToFun n)
    (fun M z => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul v w =>
          change matCounitToFun n ((relTensor (matColCorr n) (matRowCorr n)).lAct M
              (rtmul (matColCorr n) (matRowCorr n) v w)) =
            (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).lAct M
              (matCounitToFun n (rtmul (matColCorr n) (matRowCorr n) v w))
          rw [relTensor_lAct_rtmul, matCounitToFun_rtmul, matCounitToFun_rtmul]
          apply upIdM_ext
          ext i j
          change Matrix.mulVec M (matColVec v) i * matRowVec w j =
            (M * Matrix.of fun k l => matColVec v k * matRowVec w l) i j
          simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul,
            mul_assoc]
        | add p q hp hq =>
          have hl : (relTensor (matColCorr n) (matRowCorr n)).lAct M
                (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
              (relTensor (matColCorr n) (matRowCorr n)).lAct M (Submodule.Quotient.mk p) +
                (relTensor (matColCorr n) (matRowCorr n)).lAct M (Submodule.Quotient.mk q) :=
            ((relTensor (matColCorr n) (matRowCorr n)).lAction M).map_add _ _
          have hl2 : ∀ x y : (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H,
              (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).lAct M (x + y) =
                (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).lAct M x +
                  (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).lAct M y :=
            ((StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).lAction M).map_add
          rw [Submodule.Quotient.mk_add, hl, map_add, map_add, hl2, hp, hq])
    (fun z N => by
      induction z using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul v w =>
          change matCounitToFun n ((relTensor (matColCorr n) (matRowCorr n)).rAct
              (rtmul (matColCorr n) (matRowCorr n) v w) N) =
            (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).rAct
              (matCounitToFun n (rtmul (matColCorr n) (matRowCorr n) v w)) N
          rw [relTensor_rAct_rtmul, matCounitToFun_rtmul, matCounitToFun_rtmul]
          apply upIdM_ext
          ext i j
          change matColVec v i * Matrix.vecMul (matRowVec w) N j =
            ((Matrix.of fun k l => matColVec v k * matRowVec w l) * N) i j
          simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
            mul_assoc]
        | add p q hp hq =>
          have hr : (relTensor (matColCorr n) (matRowCorr n)).rAct
                (Submodule.Quotient.mk p + Submodule.Quotient.mk q) N =
              (relTensor (matColCorr n) (matRowCorr n)).rAct (Submodule.Quotient.mk p) N +
                (relTensor (matColCorr n) (matRowCorr n)).rAct (Submodule.Quotient.mk q) N :=
            ((relTensor (matColCorr n) (matRowCorr n)).rAction (MulOpposite.op N)).map_add _ _
          have hr2 : ∀ x y : (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H,
              (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).rAct (x + y) N =
                (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).rAct x N +
                  (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).rAct y N :=
            ((StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).rAction (MulOpposite.op N)).map_add
          rw [Submodule.Quotient.mk_add, hr, map_add, map_add, hr2, hp, hq])

private def matColEntry (n : ℕ)
    (X : (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H) (j : Fin n) :
    (matColCorr n).H :=
  fun i => downId X i j

private def matCounitInvFun (n : ℕ) :
    (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H →ₗ[ℂ]
      (relTensor (matColCorr n) (matRowCorr n)).H where
  toFun X :=
    ∑ j : Fin n, rtmul (matColCorr n) (matRowCorr n) (matColEntry n X j) (matRowSingle n j)
  map_add' X Y := by
    have hterm : ∀ j : Fin n,
        rtmul (matColCorr n) (matRowCorr n) (matColEntry n (X + Y) j) (matRowSingle n j) =
          rtmul (matColCorr n) (matRowCorr n) (matColEntry n X j) (matRowSingle n j) +
          rtmul (matColCorr n) (matRowCorr n) (matColEntry n Y j) (matRowSingle n j) := by
      intro j
      have hcol : matColEntry n (X + Y) j = matColEntry n X j + matColEntry n Y j := rfl
      rw [hcol]
      exact map_add ((rtmul (matColCorr n) (matRowCorr n)).flip (matRowSingle n j)) _ _
    simp_rw [hterm, Finset.sum_add_distrib]
  map_smul' c X := by
    have hterm : ∀ j : Fin n,
        rtmul (matColCorr n) (matRowCorr n) (matColEntry n (c • X) j) (matRowSingle n j) =
          c • rtmul (matColCorr n) (matRowCorr n) (matColEntry n X j) (matRowSingle n j) := by
      intro j
      have hcol : matColEntry n (c • X) j = c • matColEntry n X j := rfl
      rw [hcol]
      exact map_smul ((rtmul (matColCorr n) (matRowCorr n)).flip (matRowSingle n j)) c _
    simp_rw [hterm, ← Finset.smul_sum]
    rfl

private theorem matCounit_left_inv_pt (n : ℕ) (z : (relTensor (matColCorr n) (matRowCorr n)).H) :
    matCounitInvFun n (matCounitToFun n z) = z := by
  induction z using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      change matCounitInvFun n (matCounitToFun n (rtmul (matColCorr n) (matRowCorr n) v w)) =
        rtmul (matColCorr n) (matRowCorr n) v w
      rw [matCounitToFun_rtmul]
      change ∑ j : Fin n, rtmul (matColCorr n) (matRowCorr n)
          (show (matColCorr n).H from fun i => matColVec v i * matRowVec w j)
          (matRowSingle n j) =
        rtmul (matColCorr n) (matRowCorr n) v w
      have hterm : ∀ j : Fin n,
          rtmul (matColCorr n) (matRowCorr n)
              (show (matColCorr n).H from fun i => matColVec v i * matRowVec w j)
              (matRowSingle n j) =
            rtmul (matColCorr n) (matRowCorr n) v (matRowVec w j • matRowSingle n j) := by
        intro j
        have hv : (show (matColCorr n).H from fun i => matColVec v i * matRowVec w j) =
            matRowVec w j • v :=
          funext fun i => mul_comm (matColVec v i) (matRowVec w j)
        rw [hv]
        change ((rtmul (matColCorr n) (matRowCorr n)).flip (matRowSingle n j))
            (matRowVec w j • v) = _
        rw [map_smul ((rtmul (matColCorr n) (matRowCorr n)).flip (matRowSingle n j))
          (matRowVec w j) v]
        exact (map_smul (rtmul (matColCorr n) (matRowCorr n) v)
          (matRowVec w j) (matRowSingle n j)).symm
      simp_rw [hterm]
      rw [← map_sum (rtmul (matColCorr n) (matRowCorr n) v), matRow_sum_single n w]
    | add p q hp hq =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, hp, hq]

private def matDownAddHom (n : ℕ) :
    (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H →+
      Matrix (Fin n) (Fin n) ℂ where
  toFun := downId
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem matCounit_right_inv_pt (n : ℕ)
    (X : (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)).H) :
    matCounitToFun n (matCounitInvFun n X) = X := by
  change matCounitToFun n (∑ j : Fin n,
      rtmul (matColCorr n) (matRowCorr n) (matColEntry n X j) (matRowSingle n j)) = X
  rw [map_sum]
  rw [Finset.sum_congr rfl fun j _ => matCounitToFun_rtmul n (matColEntry n X j) (matRowSingle n j)]
  apply ULiftCarrier.ext
  ext i k
  change (matDownAddHom n (∑ j : Fin n,
      upId (Matrix.of fun r s =>
        matColVec (matColEntry n X j) r * matRowVec (matRowSingle n j) s))) i k =
    downId X i k
  have hsum : ∀ (S : Finset (Fin n)),
      (matDownAddHom n (∑ j ∈ S,
          upId (Matrix.of fun r s =>
            matColVec (matColEntry n X j) r * matRowVec (matRowSingle n j) s))) i k =
        ∑ j ∈ S, downId X i j * (Pi.single j (1 : ℂ) : Fin n → ℂ) k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero, Finset.sum_empty]
      rfl
    | @insert a s ha hs =>
      rw [Finset.sum_insert ha, map_add, Finset.sum_insert ha]
      change (matDownAddHom n (upId _)) i k +
          (matDownAddHom n (∑ j ∈ s, _)) i k = _
      rw [hs]
      rfl
  rw [hsum Finset.univ]
  have hterm : ∀ j : Fin n,
      downId X i j * (Pi.single j (1 : ℂ) : Fin n → ℂ) k = if j = k then downId X i k else 0 := by
    intro j
    rw [Pi.single_apply]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · simp
  simp_rw [hterm]
  simp

private def matCounit (n : ℕ) :
    StarAlgCorrespondenceEquiv (relTensor (matColCorr n) (matRowCorr n))
      (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ)) :=
  StarAlgCorrespondenceEquiv.mk
    (matCounitTo n)
    (StarAlgCorrespondenceHom.mk
      (matCounitInvFun n)
      (fun M X => by
        have h := congrArg (matCounitInvFun n)
          ((matCounitTo n).map_lAct M (matCounitInvFun n X))
        change matCounitInvFun n (matCounitToFun n _) =
          matCounitInvFun n ((StarAlgCorrespondence.identityLift.{0, 0}
            (Matrix (Fin n) (Fin n) ℂ)).lAct M (matCounitToFun n (matCounitInvFun n X))) at h
        rw [matCounit_left_inv_pt, matCounit_right_inv_pt] at h
        exact h.symm)
      (fun X N => by
        have h := congrArg (matCounitInvFun n)
          ((matCounitTo n).map_rAct (matCounitInvFun n X) N)
        change matCounitInvFun n (matCounitToFun n _) =
          matCounitInvFun n ((StarAlgCorrespondence.identityLift.{0, 0}
            (Matrix (Fin n) (Fin n) ℂ)).rAct (matCounitToFun n (matCounitInvFun n X)) N) at h
        rw [matCounit_left_inv_pt, matCounit_right_inv_pt] at h
        exact h.symm))
    (by ext z; exact matCounit_left_inv_pt n z)
    (by ext X; exact matCounit_right_inv_pt n X)

/-- Concrete Morita equivalence between `M_n(ℂ)` and `ℂ` (`n ≥ 1`) realized via the
column/row vector correspondences `ℂ^n`. -/
def matrixMoritaCorrespondence (n : ℕ) [NeZero n] :
    CorrespondenceMoritaEquivalence (Matrix (Fin n) (Fin n) ℂ) ℂ :=
  CorrespondenceMoritaEquivalence.mk
    (matColCorr n)
    (matRowCorr n)
    (matUnit n)
    (matCounit n)
    (fun x => by
      induction x using Submodule.Quotient.induction_on with
      | H t =>
        induction t using TensorProduct.inductionOn with
        | tmul v c =>
          change relTensorLeftLiftContraction (matColCorr n)
              ((StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n))
                ((relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom
                  ((StarAlgCorrespondenceHom.whiskerLeft (matColCorr n) (matUnit n).toHom)
                    (rtmul (matColCorr n) (StarAlgCorrespondence.identityLift.{0, 0} ℂ) v c)))) =
            relTensorRightLiftContraction (matColCorr n)
              (rtmul (matColCorr n) (StarAlgCorrespondence.identityLift.{0, 0} ℂ) v c)
          rw [StarAlgCorrespondenceHom.whiskerLeft_rtmul]
          change relTensorLeftLiftContraction (matColCorr n)
              ((StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n))
                ((relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom
                  (rtmul (matColCorr n) (relTensor (matRowCorr n) (matColCorr n)) v
                    (downId c • rtmul (matRowCorr n) (matColCorr n)
                      (matRowUnitElemR n) (matRowUnitElemC n))))) =
            (matColCorr n).rAct v (downId c)
          have hsm1 : rtmul (matColCorr n) (relTensor (matRowCorr n) (matColCorr n)) v
                (downId c • rtmul (matRowCorr n) (matColCorr n)
                  (matRowUnitElemR n) (matRowUnitElemC n)) =
              downId c • rtmul (matColCorr n) (relTensor (matRowCorr n) (matColCorr n)) v
                (rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n)) :=
            map_smul (rtmul (matColCorr n) (relTensor (matRowCorr n) (matColCorr n)) v) (downId c) _
          rw [hsm1]
          have hmap1 : ∀ z, ((relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom)
                (downId c • z) =
              downId c • ((relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom z) :=
            (relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom.map_smul (downId c)
          rw [hmap1]
          have hmap2 : ∀ z, (StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n))
                (downId c • z) =
              downId c • (StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n) z) :=
            (StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n)).map_smul (downId c)
          rw [hmap2, map_smul (relTensorLeftLiftContraction (matColCorr n)) (downId c)]
          change downId c • relTensorLeftLiftContraction (matColCorr n)
              ((StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n))
                ((relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom
                  (rtmul (matColCorr n) (relTensor (matRowCorr n) (matColCorr n)) v
                    (rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n))))) =
            downId c • v
          congr 1
          have hassoc : ((relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom)
                (rtmul (matColCorr n) (relTensor (matRowCorr n) (matColCorr n)) v
                  (rtmul (matRowCorr n) (matColCorr n) (matRowUnitElemR n) (matRowUnitElemC n))) =
              rtmul (relTensor (matColCorr n) (matRowCorr n)) (matColCorr n)
                (rtmul (matColCorr n) (matRowCorr n) v (matRowUnitElemR n)) (matRowUnitElemC n) := by
            change assocInvLM (matColCorr n) (matRowCorr n) (matColCorr n) _ = _
            exact assocInvLM_rtmul (matColCorr n) (matRowCorr n) (matColCorr n)
              v (matRowUnitElemR n) (matRowUnitElemC n)
          rw [hassoc]
          change relTensorLeftLiftContraction (matColCorr n)
              ((StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n))
                (rtmul (relTensor (matColCorr n) (matRowCorr n)) (matColCorr n)
                  (rtmul (matColCorr n) (matRowCorr n) v (matRowUnitElemR n)) (matRowUnitElemC n))) = v
          rw [StarAlgCorrespondenceHom.whiskerRight_rtmul]
          change relTensorLeftLiftContraction (matColCorr n)
              (rtmul (StarAlgCorrespondence.identityLift.{0, 0} (Matrix (Fin n) (Fin n) ℂ))
                (matColCorr n)
                (matCounitToFun n (rtmul (matColCorr n) (matRowCorr n) v (matRowUnitElemR n)))
                (matRowUnitElemC n)) = v
          rw [matCounitToFun_rtmul]
          change Matrix.mulVec (Matrix.of fun i j =>
              matColVec v i * matRowVec (matRowUnitElemR n) j)
            (matColVec (matRowUnitElemC n)) = v
          refine funext fun i => ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, matRowVec, matColVec,
            matRowUnitElemR, matRowUnitElemC, matRowUnitElem, Pi.single_apply]
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hmem
            exact (hmem (Finset.mem_univ 0)).elim
        | add p q hp hq =>
          dsimp only [StarAlgCorrespondenceEquiv.whiskerLeft, StarAlgCorrespondenceEquiv.whiskerRight]
          have h1 : ∀ z₁ z₂, StarAlgCorrespondenceHom.whiskerLeft (matColCorr n) (matUnit n).toHom
                (z₁ + z₂) =
              StarAlgCorrespondenceHom.whiskerLeft (matColCorr n) (matUnit n).toHom z₁ +
                StarAlgCorrespondenceHom.whiskerLeft (matColCorr n) (matUnit n).toHom z₂ :=
            (StarAlgCorrespondenceHom.whiskerLeft (matColCorr n) (matUnit n).toHom).map_add
          have h2 : ∀ z₁ z₂, (relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom
                (z₁ + z₂) =
              (relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom z₁ +
                (relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom z₂ :=
            (relTensor_assoc (matColCorr n) (matRowCorr n) (matColCorr n)).invHom.map_add
          have h3 : ∀ z₁ z₂, StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n)
                (z₁ + z₂) =
              StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n) z₁ +
                StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n) z₂ :=
            (StarAlgCorrespondenceHom.whiskerRight (matCounit n).toHom (matColCorr n)).map_add
          rw [Submodule.Quotient.mk_add, h1, h2, h3, map_add, map_add]
          dsimp only [StarAlgCorrespondenceEquiv.whiskerLeft, StarAlgCorrespondenceEquiv.whiskerRight] at hp hq
          rw [hp, hq])

/-- Bridge theorem relating the correspondence-level Morita equivalence `matrixMoritaCorrespondence n`
with Mathlib's `moritaEquivalenceMatrix` and `Cl11MoritaNeutralStabilization`. -/
theorem matrixMoritaCorrespondence_bridge (n : ℕ) [NeZero n] :
    IsMoritaEquivalent ℂ (Matrix (Fin n) (Fin n) ℂ) ℂ ∧
      Nonempty (MoritaEquivalence ℂ ℂ (Matrix (Fin n) (Fin n) ℂ)) ∧
      IsMoritaEquivalent ℝ (InfoGeometry.Clifford.TowerMatrix.Mat n) ℝ :=
  ⟨⟨⟨(matrixMoritaCorrespondence n).toMathlibMoritaEquivalence⟩⟩,
    ⟨moritaEquivalenceMatrix ℂ ℂ (0 : Fin n)⟩,
    ⟨⟨InfoGeometry.Canonical.Cl11MoritaNeutralStabilization.stageMoritaEquivalence n⟩⟩⟩

end MatrixMorita

/-! ### 5.3 Invertible Correspondences Force Commutant Isomorphism -/

section InvertibleCommutants

variable {A : Type u₁} {B : Type u₂}
variable [Ring A] [Algebra ℂ A] [StarRing A]
variable [Ring B] [Algebra ℂ B] [StarRing B]

/-- The `ℂ`-subalgebra of left-`A`-linear endomorphisms `End_A(C.H)` of an algebraic
`A`-`B` correspondence `C`. -/
def LeftEnd (C : StarAlgCorrespondence.{u₁, u₂, v} A B) : Subalgebra ℂ (Module.End ℂ C.H) where
  carrier := { T : Module.End ℂ C.H | ∀ a : A, Commute T (C.lAction a) }
  mul_mem' {T₁ T₂} h₁ h₂ a := (h₁ a).mul_left (h₂ a)
  one_mem' a := Commute.one_left (C.lAction a)
  add_mem' {T₁ T₂} h₁ h₂ a := (h₁ a).add_left (h₂ a)
  zero_mem' a := Commute.zero_left (C.lAction a)
  algebraMap_mem' c a := by
    change Commute (algebraMap ℂ (Module.End ℂ C.H) c) (C.lAction a)
    exact Algebra.commute_algebraMap_left c (C.lAction a)

/-- Canonical `ℂ`-algebra map `Bᵐᵒᵖ →ₐ[ℂ] LeftEnd C` given by the right action of `C`. -/
def leftEndRightAction (C : StarAlgCorrespondence.{u₁, u₂, v} A B) :
    Bᵐᵒᵖ →ₐ[ℂ] LeftEnd C :=
  C.rAction.codRestrict (LeftEnd C) fun b a => (C.commute_actions a b.unop).symm

private def tensorRightEnd
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (T : LeftEnd M) : (relTensor N M).H →ₗ[ℂ] (relTensor N M).H :=
  RelativeTensor.lift
    (LinearMap.mk₂ ℂ (fun n m => rtmul N M n (T.1 m))
      (fun n₁ n₂ m => map_add ((rtmul N M).flip (T.1 m)) n₁ n₂)
      (fun c n m => map_smul ((rtmul N M).flip (T.1 m)) c n)
      (fun n m₁ m₂ => by
        rw [T.1.map_add, map_add (rtmul N M n)])
      (fun c n m => by
        rw [T.1.map_smul, map_smul (rtmul N M n)]))
    (fun n a m => by
      change rtmul N M (N.rAct n a) (T.1 m) = rtmul N M n (T.1 (M.lAct a m))
      have hcomm : T.1 (M.lAct a m) = M.lAct a (T.1 m) :=
        congrArg (fun φ : Module.End ℂ M.H => φ m) (T.2 a)
      rw [hcomm, rtmul_balanced])

private theorem tensorRightEnd_rtmul
    (N : StarAlgCorrespondence.{u₂, u₁, max u₁ u₂} B A)
    (M : StarAlgCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (T : LeftEnd M) (n : N.H) (m : M.H) :
    tensorRightEnd N M T (rtmul N M n m) = rtmul N M n (T.1 m) := by
  rw [tensorRightEnd, RelativeTensor.lift_rtmul]
  rfl

private def triangleLeftEval (E : CorrespondenceMoritaEquivalence A B) :
    (relTensor E.forward (relTensor E.backward E.forward)).H →ₗ[ℂ] E.forward.H :=
  (relTensorLeftLiftContraction E.forward).comp
    ((StarAlgCorrespondenceHom.whiskerRight E.counit.toHom E.forward).toLinearMap.comp
      (relTensor_assoc E.forward E.backward E.forward).invHom.toLinearMap)

private theorem triangleLeftEval_rtmul_rtmul
    (E : CorrespondenceMoritaEquivalence A B)
    (m : E.forward.H) (n : E.backward.H) (m' : E.forward.H) :
    triangleLeftEval E
        (rtmul E.forward (relTensor E.backward E.forward) m (rtmul E.backward E.forward n m')) =
      E.forward.lAct (downId (E.counit.toHom (rtmul E.forward E.backward m n))) m' := by
  dsimp [triangleLeftEval]
  change (relTensorLeftLiftContraction E.forward)
      ((StarAlgCorrespondenceHom.whiskerRight E.counit.toHom E.forward)
        (assocInvLM E.forward E.backward E.forward
          (rtmul E.forward (relTensor E.backward E.forward) m (rtmul E.backward E.forward n m')))) = _
  rw [assocInvLM_rtmul, StarAlgCorrespondenceHom.whiskerRight_rtmul]
  change relTensorLeftLiftContraction E.forward
      (rtmul (StarAlgCorrespondence.identityLift.{u₁, u₂} A) E.forward
        (E.counit.toHom (rtmul E.forward E.backward m n)) m') = _
  rw [relTensorLeftLiftContraction, RelativeTensor.lift_rtmul]
  rfl

private theorem triangleLeftEval_tensorRightEnd
    (E : CorrespondenceMoritaEquivalence A B) (T : LeftEnd E.forward)
    (m : E.forward.H) (w : (relTensor E.backward E.forward).H) :
    triangleLeftEval E
        (rtmul E.forward (relTensor E.backward E.forward) m
          (tensorRightEnd E.backward E.forward T w)) =
      T.1 (triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m w)) := by
  induction w using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul n m' =>
      change triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m
          (tensorRightEnd E.backward E.forward T (rtmul E.backward E.forward n m'))) =
        T.1 (triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m
          (rtmul E.backward E.forward n m')))
      rw [tensorRightEnd_rtmul, triangleLeftEval_rtmul_rtmul, triangleLeftEval_rtmul_rtmul]
      have hcomm := congrArg (fun φ : Module.End ℂ E.forward.H => φ m')
        (T.2 (downId (E.counit.toHom (rtmul E.forward E.backward m n))))
      exact hcomm.symm
    | add p q hp hq =>
      have hadd : rtmul E.forward (relTensor E.backward E.forward) m
            (tensorRightEnd E.backward E.forward T (Submodule.Quotient.mk p) +
              tensorRightEnd E.backward E.forward T (Submodule.Quotient.mk q)) =
          rtmul E.forward (relTensor E.backward E.forward) m
            (tensorRightEnd E.backward E.forward T (Submodule.Quotient.mk p)) +
          rtmul E.forward (relTensor E.backward E.forward) m
            (tensorRightEnd E.backward E.forward T (Submodule.Quotient.mk q)) :=
        map_add (rtmul E.forward (relTensor E.backward E.forward) m) _ _
      have hadd2 : rtmul E.forward (relTensor E.backward E.forward) m
            (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
          rtmul E.forward (relTensor E.backward E.forward) m (Submodule.Quotient.mk p) +
          rtmul E.forward (relTensor E.backward E.forward) m (Submodule.Quotient.mk q) :=
        map_add (rtmul E.forward (relTensor E.backward E.forward) m) _ _
      rw [Submodule.Quotient.mk_add, map_add, hadd, map_add, hadd2, map_add, T.1.map_add, hp, hq]

private theorem triangleLeftEval_rAct
    (E : CorrespondenceMoritaEquivalence A B)
    (m : E.forward.H) (w : (relTensor E.backward E.forward).H) (b : B) :
    triangleLeftEval E
        (rtmul E.forward (relTensor E.backward E.forward) m
          ((relTensor E.backward E.forward).rAct w b)) =
      E.forward.rAct (triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m w)) b := by
  induction w using Submodule.Quotient.induction_on with
  | H t =>
    induction t using TensorProduct.inductionOn with
    | tmul n m' =>
      change triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m
          ((relTensor E.backward E.forward).rAct (rtmul E.backward E.forward n m') b)) =
        E.forward.rAct (triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m
          (rtmul E.backward E.forward n m'))) b
      rw [relTensor_rAct_rtmul, triangleLeftEval_rtmul_rtmul, triangleLeftEval_rtmul_rtmul]
      exact E.forward.lAct_rAct _ m' b
    | add p q hp hq =>
      have hr : (relTensor E.backward E.forward).rAct
            (Submodule.Quotient.mk p + Submodule.Quotient.mk q) b =
          (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk p) b +
            (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk q) b :=
        ((relTensor E.backward E.forward).rAction (MulOpposite.op b)).map_add _ _
      have hadd1 : rtmul E.forward (relTensor E.backward E.forward) m
            ((relTensor E.backward E.forward).rAct (Submodule.Quotient.mk p) b +
              (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk q) b) =
          rtmul E.forward (relTensor E.backward E.forward) m
            ((relTensor E.backward E.forward).rAct (Submodule.Quotient.mk p) b) +
          rtmul E.forward (relTensor E.backward E.forward) m
            ((relTensor E.backward E.forward).rAct (Submodule.Quotient.mk q) b) :=
        map_add (rtmul E.forward (relTensor E.backward E.forward) m) _ _
      have hadd2 : rtmul E.forward (relTensor E.backward E.forward) m
            (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
          rtmul E.forward (relTensor E.backward E.forward) m (Submodule.Quotient.mk p) +
          rtmul E.forward (relTensor E.backward E.forward) m (Submodule.Quotient.mk q) :=
        map_add (rtmul E.forward (relTensor E.backward E.forward) m) _ _
      have hr2 : ∀ x y : E.forward.H,
          E.forward.rAct (x + y) b = E.forward.rAct x b + E.forward.rAct y b :=
        (E.forward.rAction (MulOpposite.op b)).map_add
      rw [Submodule.Quotient.mk_add, hr, hadd1, map_add, hadd2, map_add, hr2, hp, hq]

private theorem triangleLeftEval_unit
    (E : CorrespondenceMoritaEquivalence A B) (m : E.forward.H) :
    triangleLeftEval E
        (rtmul E.forward (relTensor E.backward E.forward) m (E.unit.toHom (upId 1))) = m := by
  have htri := E.triangle_left
    (rtmul E.forward (StarAlgCorrespondence.identityLift.{u₂, u₁} B) m (upId 1))
  dsimp only [StarAlgCorrespondenceEquiv.whiskerLeft, StarAlgCorrespondenceEquiv.whiskerRight] at htri
  rw [StarAlgCorrespondenceHom.whiskerLeft_rtmul] at htri
  change triangleLeftEval E (rtmul E.forward (relTensor E.backward E.forward) m
      (E.unit.toHom (upId 1))) = E.forward.rAct m 1 at htri
  rw [htri]
  change (E.forward.rAction (MulOpposite.op 1)) m = m
  simp

/-- For an invertible correspondence `E : CorrespondenceMoritaEquivalence A B`, the right action
induces an algebra isomorphism `Bᵐᵒᵖ ≃ₐ[ℂ] LeftEnd E.forward` identifying `Bᵐᵒᵖ` with the
algebra of left-`A`-linear endomorphisms `End_A(E.forward.H)`. -/
def invertible_correspondence_implies_commutant_iso
    (E : CorrespondenceMoritaEquivalence A B) :
    Bᵐᵒᵖ ≃ₐ[ℂ] LeftEnd E.forward :=
  AlgEquiv.ofBijective (leftEndRightAction E.forward)
    ⟨by
      intro b₁ b₂ hb
      have heq : ∀ m : E.forward.H,
          E.forward.rAct m b₁.unop = E.forward.rAct m b₂.unop := fun m =>
        congrArg (fun T : LeftEnd E.forward => T.1 m) hb
      have hten : ∀ w : (relTensor E.backward E.forward).H,
          (relTensor E.backward E.forward).rAct w b₁.unop =
            (relTensor E.backward E.forward).rAct w b₂.unop := by
        intro w
        induction w using Submodule.Quotient.induction_on with
        | H t =>
          induction t using TensorProduct.inductionOn with
          | tmul n m =>
            change (relTensor E.backward E.forward).rAct (rtmul E.backward E.forward n m) b₁.unop =
              (relTensor E.backward E.forward).rAct (rtmul E.backward E.forward n m) b₂.unop
            rw [relTensor_rAct_rtmul, relTensor_rAct_rtmul, heq m]
          | add p q hp hq =>
            have hr1 : (relTensor E.backward E.forward).rAct
                  (Submodule.Quotient.mk p + Submodule.Quotient.mk q) b₁.unop =
                (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk p) b₁.unop +
                  (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk q) b₁.unop :=
              ((relTensor E.backward E.forward).rAction (MulOpposite.op b₁.unop)).map_add _ _
            have hr2 : (relTensor E.backward E.forward).rAct
                  (Submodule.Quotient.mk p + Submodule.Quotient.mk q) b₂.unop =
                (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk p) b₂.unop +
                  (relTensor E.backward E.forward).rAct (Submodule.Quotient.mk q) b₂.unop :=
              ((relTensor E.backward E.forward).rAction (MulOpposite.op b₂.unop)).map_add _ _
            rw [Submodule.Quotient.mk_add, hr1, hr2, hp, hq]
      have hunit := congrArg E.unit.invHom (hten (E.unit.toHom (upId 1)))
      have hinv1 : E.unit.invHom ((relTensor E.backward E.forward).rAct
            (E.unit.toHom (upId 1)) b₁.unop) =
          upId (1 * b₁.unop) := by
        have hm := (E.unit.invHom.map_rAct (E.unit.toHom (upId 1)) b₁.unop).symm
        change _ = E.unit.invHom ((relTensor E.backward E.forward).rAct
            (E.unit.toHom (upId 1)) b₁.unop) at hm
        rw [← hm, E.unit.symm_apply_apply]
        rfl
      have hinv2 : E.unit.invHom ((relTensor E.backward E.forward).rAct
            (E.unit.toHom (upId 1)) b₂.unop) =
          upId (1 * b₂.unop) := by
        have hm := (E.unit.invHom.map_rAct (E.unit.toHom (upId 1)) b₂.unop).symm
        change _ = E.unit.invHom ((relTensor E.backward E.forward).rAct
            (E.unit.toHom (upId 1)) b₂.unop) at hm
        rw [← hm, E.unit.symm_apply_apply]
        rfl
      rw [hinv1, hinv2, one_mul, one_mul] at hunit
      exact MulOpposite.unop_injective (congrArg downId hunit),
    by
      intro T
      let b : B := downId (E.unit.invHom
        (tensorRightEnd E.backward E.forward T (E.unit.toHom (upId 1))))
      refine ⟨MulOpposite.op b, Subtype.ext (LinearMap.ext fun m => ?_)⟩
      have hrel : tensorRightEnd E.backward E.forward T (E.unit.toHom (upId 1)) =
          (relTensor E.backward E.forward).rAct (E.unit.toHom (upId 1)) b := by
        have h1 : E.unit.invHom (tensorRightEnd E.backward E.forward T (E.unit.toHom (upId 1))) =
            (StarAlgCorrespondence.identityLift.{u₂, u₁} B).rAct (upId 1) b := by
          apply ULiftCarrier.ext
          change b = 1 * b
          exact (one_mul b).symm
        have h2 := congrArg E.unit.toHom h1
        rw [E.unit.apply_symm_apply, E.unit.toHom.map_rAct] at h2
        exact h2
      have hT : T.1 m = triangleLeftEval E
          (rtmul E.forward (relTensor E.backward E.forward) m
            (tensorRightEnd E.backward E.forward T (E.unit.toHom (upId 1)))) := by
        rw [triangleLeftEval_tensorRightEnd, triangleLeftEval_unit]
      rw [hT, hrel, triangleLeftEval_rAct, triangleLeftEval_unit]
      rfl⟩

/-- The `ℂ`-`*`-subalgebra `HilbertLeftCommutant C` of bounded linear operators on `C.H`
commuting with the left `A`-representation of a `HilbertCorrespondence`. -/
def HilbertLeftCommutant (C : HilbertCorrespondence.{u₁, u₂, v} A B) :
    StarSubalgebra ℂ (C.H →L[ℂ] C.H) where
  carrier := { T : C.H →L[ℂ] C.H | ∀ a : A, Commute T (C.leftRep a) }
  mul_mem' {T₁ T₂} h₁ h₂ a := (h₁ a).mul_left (h₂ a)
  one_mem' a := Commute.one_left (C.leftRep a)
  add_mem' {T₁ T₂} h₁ h₂ a := (h₁ a).add_left (h₂ a)
  zero_mem' a := Commute.zero_left (C.leftRep a)
  algebraMap_mem' c a := Algebra.commute_algebraMap_left c (C.leftRep a)
  star_mem' {T} h a := by
    change star T * C.leftRep a = C.leftRep a * star T
    calc
      star T * C.leftRep a = star T * star (C.leftRep (star a)) := by
        rw [map_star, star_star]
      _ = star (C.leftRep (star a) * T) := (star_mul _ _).symm
      _ = star (T * C.leftRep (star a)) := by rw [(h (star a)).eq]
      _ = star (C.leftRep (star a)) * star T := star_mul _ _
      _ = C.leftRep a * star T := by rw [map_star, star_star]

private def leftEndTransport {M₁ M₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (h : M₁ = M₂) : LeftEnd M₁ ≃ₐ[ℂ] LeftEnd M₂ :=
  h ▸ AlgEquiv.refl

private theorem leftEndTransport_rightAction {M₁ M₂ : StarAlgCorrespondence.{u₁, u₂, v} A B}
    (h : M₁ = M₂) (b : Bᵐᵒᵖ) :
    leftEndTransport h (leftEndRightAction M₁ b) = leftEndRightAction M₂ b := by
  subst h
  rfl

/-- Hilbert-level commutant isomorphism: if a `HilbertCorrespondence A B` underlies an
invertible correspondence `E : CorrespondenceMoritaEquivalence A B`, then `Bᵐᵒᵖ` is
`*`-isomorphic to `HilbertLeftCommutant C`. -/
def hilbert_invertible_correspondence_commutant_iso
    (C : HilbertCorrespondence.{u₁, u₂, max u₁ u₂} A B)
    (E : CorrespondenceMoritaEquivalence A B)
    (hE : E.forward = C.toStarAlgCorrespondence) :
    Bᵐᵒᵖ ≃⋆ₐ[ℂ] HilbertLeftCommutant C :=
  let e : Bᵐᵒᵖ ≃ₐ[ℂ] LeftEnd C.toStarAlgCorrespondence :=
    (invertible_correspondence_implies_commutant_iso E).trans (leftEndTransport hE)
  StarAlgEquiv.ofBijective
    (C.rightRep.codRestrict (HilbertLeftCommutant C) fun b a => (C.left_right_comm a b.unop).symm)
    ⟨by
      intro b₁ b₂ hb
      have he1 : leftEndRightAction C.toStarAlgCorrespondence b₁ =
          leftEndRightAction C.toStarAlgCorrespondence b₂ := by
        apply Subtype.ext
        ext m
        exact congrArg (fun T : HilbertLeftCommutant C => T.1 m) hb
      have he2 : e b₁ = e b₂ := by
        change leftEndTransport hE (leftEndRightAction E.forward b₁) =
          leftEndTransport hE (leftEndRightAction E.forward b₂)
        rw [leftEndTransport_rightAction hE b₁, leftEndTransport_rightAction hE b₂, he1]
      exact e.injective he2,
    by
      intro T
      have hT_mem : T.1.toLinearMap ∈ LeftEnd C.toStarAlgCorrespondence := by
        intro a
        ext m
        exact congrArg (fun S : C.H →L[ℂ] C.H => S m) (T.2 a)
      obtain ⟨b, hb⟩ := e.surjective ⟨T.1.toLinearMap, hT_mem⟩
      have hb' : leftEndRightAction C.toStarAlgCorrespondence b = ⟨T.1.toLinearMap, hT_mem⟩ := by
        rw [← leftEndTransport_rightAction hE b]
        exact hb
      refine ⟨b, Subtype.ext (ContinuousLinearMap.ext fun m => ?_)⟩
      exact congrArg (fun S : LeftEnd C.toStarAlgCorrespondence => S.1 m) hb'⟩

/-- Von Neumann correspondence commutant isomorphism: if `V : VNaCorrespondence M N` underlies
an invertible algebraic correspondence `E`, then `Nᵐᵒᵖ` is `*`-isomorphic to `HilbertLeftCommutant`. -/
def vna_invertible_correspondence_commutant_iso
    {H₁ : Type u₁} {H₂ : Type u₂}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (V : VNaCorrespondence.{u₁, u₂, max u₁ u₂} M N)
    (E : CorrespondenceMoritaEquivalence M.toStarSubalgebra N.toStarSubalgebra)
    (hE : E.forward = V.toHilbertCorrespondence.toStarAlgCorrespondence) :
    N.toStarSubalgebraᵐᵒᵖ ≃⋆ₐ[ℂ] ↥(HilbertLeftCommutant V.toHilbertCorrespondence) :=
  hilbert_invertible_correspondence_commutant_iso V.toHilbertCorrespondence E hE

end InvertibleCommutants

/-! ### 5.4 Separating Counterexamples (General Correspondences ≠ Morita Equivalences) -/

section Counterexamples

@[reducible] private def SepH2 : Type 0 := EuclideanSpace ℂ (Fin 2)

private def sepBasis0 : SepH2 :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun i => if i = 0 then 1 else 0)

private def sepBasis1 : SepH2 :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun i => if i = 1 then 1 else 0)

private def sepProj0 : SepH2 →L[ℂ] SepH2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℂ)).symm (fun i => if i = 0 then v.ofLp 0 else 0)
      map_add' := fun u v => PiLp.ext fun i => by
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c v => PiLp.ext fun i => by
        by_cases hi : i = 0 <;> simp [hi] }

private def sepScalarCLM (H : Type 0)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ℂ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun c := c • (1 : H →L[ℂ] H)
  map_one' := one_smul ℂ (1 : H →L[ℂ] H)
  map_mul' a b := ContinuousLinearMap.ext fun x => by
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x
  map_zero' := zero_smul ℂ (1 : H →L[ℂ] H)
  map_add' a b := add_smul a b (1 : H →L[ℂ] H)
  commutes' _ := rfl
  map_star' c := by rw [star_smul, star_one]

private def sepScalarOpCLM (H : Type 0)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ℂᵐᵒᵖ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun c := c.unop • (1 : H →L[ℂ] H)
  map_one' := one_smul ℂ (1 : H →L[ℂ] H)
  map_mul' a b := ContinuousLinearMap.ext fun x => by
    change (a * b).unop • x = a.unop • (b.unop • x)
    change (b.unop * a.unop) • x = a.unop • (b.unop • x)
    rw [mul_comm b.unop a.unop, mul_smul]
  map_zero' := zero_smul ℂ (1 : H →L[ℂ] H)
  map_add' a b := add_smul a.unop b.unop (1 : H →L[ℂ] H)
  commutes' _ := rfl
  map_star' c := by rw [star_smul, star_one, MulOpposite.unop_star]

/-- Faithful `ℂ`-`ℂ` Hilbert correspondence on `ℂ²` (`leftRep` and `rightRep` both injective),
which nevertheless fails to be Morita-invertible because its commutant `M₂(ℂ)` strictly
contains `ℂᵐᵒᵖ`. -/
def nonInvertibleFaithfulCorr : HilbertCorrespondence.{0, 0, 0} ℂ ℂ :=
  HilbertCorrespondence.mk
    SepH2
    (sepScalarCLM SepH2)
    (sepScalarOpCLM SepH2)
    (fun a b => ContinuousLinearMap.ext fun v => by
      change a • (b • v) = b • (a • v)
      exact smul_comm a b v)

private def sepProj0Corr : nonInvertibleFaithfulCorr.H →L[ℂ] nonInvertibleFaithfulCorr.H :=
  sepProj0

theorem nonInvertibleFaithfulCorr_faithful :
    Function.Injective nonInvertibleFaithfulCorr.leftRep ∧
      Function.Injective nonInvertibleFaithfulCorr.rightRep := by
  refine ⟨fun a b hab => ?_, fun a b hab => MulOpposite.unop_injective ?_⟩
  · have h0 := congrArg (fun T : SepH2 →L[ℂ] SepH2 => (T sepBasis0).ofLp 0) hab
    change a * 1 = b * 1 at h0
    simpa using h0
  · have h0 := congrArg (fun T : SepH2 →L[ℂ] SepH2 => (T sepBasis0).ofLp 0) hab
    change a.unop * 1 = b.unop * 1 at h0
    simpa using h0

theorem nonInvertibleFaithfulCorr_not_morita :
    ∀ E : CorrespondenceMoritaEquivalence ℂ ℂ,
      E.forward ≠ nonInvertibleFaithfulCorr.toStarAlgCorrespondence := by
  intro E hE
  have hmem : sepProj0Corr ∈ HilbertLeftCommutant nonInvertibleFaithfulCorr := by
    intro a
    exact ContinuousLinearMap.ext fun v => PiLp.ext fun i => by
      change (sepProj0 (a • (show SepH2 from v))).ofLp i =
        (a • (show SepH2 from sepProj0 v)).ofLp i
      rw [sepProj0.map_smul]
  let iso := hilbert_invertible_correspondence_commutant_iso nonInvertibleFaithfulCorr E hE
  obtain ⟨b, hb⟩ := iso.surjective ⟨sepProj0Corr, hmem⟩
  have h0 := congrArg
    (fun T : HilbertLeftCommutant nonInvertibleFaithfulCorr =>
      (show SepH2 from T.1 sepBasis0).ofLp 0) hb
  have h1 := congrArg
    (fun T : HilbertLeftCommutant nonInvertibleFaithfulCorr =>
      (show SepH2 from T.1 sepBasis1).ofLp 1) hb
  have hb0 : b.unop = 1 := by
    change b.unop * (sepBasis0.ofLp 0) = (sepProj0 sepBasis0).ofLp 0 at h0
    simpa [sepBasis0, sepProj0] using h0
  have hb1 : b.unop = 0 := by
    change b.unop * (sepBasis1.ofLp 1) = (sepProj0 sepBasis1).ofLp 1 at h1
    simpa [sepBasis1, sepProj0] using h1
  exact one_ne_zero (hb0.symm.trans hb1)

private def prodFstStarAlgHom : (ℂ × ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun z := z.1 • (1 : ℂ →L[ℂ] ℂ)
  map_one' := one_smul ℂ (1 : ℂ →L[ℂ] ℂ)
  map_mul' a b := ContinuousLinearMap.ext fun x => by
    change (a.1 * b.1) • x = a.1 • (b.1 • x)
    exact mul_smul a.1 b.1 x
  map_zero' := zero_smul ℂ (1 : ℂ →L[ℂ] ℂ)
  map_add' a b := add_smul a.1 b.1 (1 : ℂ →L[ℂ] ℂ)
  commutes' _ := rfl
  map_star' z := by
    rw [star_smul, star_one]
    rfl

/-- Unital `(ℂ × ℂ)`-`ℂ` Hilbert correspondence on `ℂ` via the first coordinate projection,
separating general unital correspondences from faithful / Morita-invertible ones. -/
def nonFaithfulProjectionCorr : HilbertCorrespondence.{0, 0, 0} (ℂ × ℂ) ℂ :=
  HilbertCorrespondence.mk
    ℂ
    prodFstStarAlgHom
    (sepScalarOpCLM ℂ)
    (fun a b => ContinuousLinearMap.ext fun x => by
      change a.1 • (b • x) = b • (a.1 • x)
      exact smul_comm a.1 b x)

theorem nonFaithfulProjectionCorr_not_faithful :
    ¬ Function.Injective nonFaithfulProjectionCorr.leftRep := by
  intro hinj
  have hEq : nonFaithfulProjectionCorr.leftRep (0, 1) =
      nonFaithfulProjectionCorr.leftRep (0, 0) :=
    ContinuousLinearMap.ext fun x => by
      change (0 : ℂ) • x = (0 : ℂ) • x
      rfl
  have hpair := hinj hEq
  exact one_ne_zero (congrArg Prod.snd hpair)

theorem nonFaithfulProjectionCorr_not_morita :
    ∀ E : CorrespondenceMoritaEquivalence (ℂ × ℂ) ℂ,
      E.forward ≠ nonFaithfulProjectionCorr.toStarAlgCorrespondence := by
  intro E hE
  have hkill : (E.forward.lAction (0, 1)) = 0 := by
    rw [hE]
    exact LinearMap.ext fun x => by
      change (0 : ℂ) • x = 0
      exact zero_smul ℂ x
  have hten_all : ∀ w : (relTensor E.forward E.backward).H,
      (relTensor E.forward E.backward).lAct (0, 1) w = 0 := by
    intro w
    induction w using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.inductionOn with
      | tmul m n =>
        change (relTensor E.forward E.backward).lAct (0, 1) (rtmul E.forward E.backward m n) = 0
        rw [relTensor_lAct_rtmul]
        have hm : E.forward.lAct (0, 1) m = 0 :=
          congrArg (fun φ : Module.End ℂ E.forward.H => φ m) hkill
        rw [hm]
        exact map_zero ((rtmul E.forward E.backward).flip n)
      | add p q hp hq =>
        have hl : (relTensor E.forward E.backward).lAct (0, 1)
              (Submodule.Quotient.mk p + Submodule.Quotient.mk q) =
            (relTensor E.forward E.backward).lAct (0, 1) (Submodule.Quotient.mk p) +
              (relTensor E.forward E.backward).lAct (0, 1) (Submodule.Quotient.mk q) :=
          ((relTensor E.forward E.backward).lAction (0, 1)).map_add _ _
        rw [Submodule.Quotient.mk_add, hl, hp, hq, add_zero]
  have hid : (StarAlgCorrespondence.identityLift.{0, 0} (ℂ × ℂ)).lAct (0, 1) (upId (1 : ℂ × ℂ)) = 0 := by
    have hc := congrArg E.counit.toHom (hten_all (E.counit.invHom (upId (1 : ℂ × ℂ))))
    have hz : E.counit.toHom 0 = 0 := E.counit.toHom.toLinearMap.map_zero
    rw [E.counit.toHom.map_lAct, E.counit.apply_symm_apply, hz] at hc
    exact hc
  have hbad := congrArg downId hid
  change ((0, 1) * (1 : ℂ × ℂ)) = (0 : ℂ × ℂ) at hbad
  rw [mul_one] at hbad
  exact one_ne_zero (congrArg Prod.snd hbad)

end Counterexamples

end MoritaAndCommutants

/-! =========================================================================
    6. E3b Route (i): Tracial GNS Right-Action Supply & Boundedness Obstruction
    ========================================================================= -/

section TracialGNSRoute

section GenericTracial

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem rightMulMapGNS_apply_gnsVector
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (b a : A) :
    f.rightMulMapGNS htr b ((f.toPreGNS a : f.PreGNS) : f.GNS) =
      ((f.toPreGNS (a * b) : f.PreGNS) : f.GNS) := by
  exact f.rightMulMapGNS_toPreGNS htr b a

private theorem gns_completion_ext {f : A →ₚ[ℂ] ℂ} {T₁ T₂ : f.GNS →L[ℂ] f.GNS}
    (h : ∀ a : A,
      T₁ ((f.toPreGNS a : f.PreGNS) : f.GNS) =
        T₂ ((f.toPreGNS a : f.PreGNS) : f.GNS)) :
    T₁ = T₂ := by
  refine ContinuousLinearMap.ext fun z => ?_
  induction z using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq T₁.continuous T₂.continuous
  | ih x =>
    have hx : x = f.toPreGNS (f.ofPreGNS x) := (f.toPreGNS_ofPreGNS x).symm
    rw [hx]
    exact h (f.ofPreGNS x)

theorem tracial_right_anti_mul
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (b₁ b₂ : A) :
    f.rightMulMapGNS htr (b₁ * b₂) =
      f.rightMulMapGNS htr b₂ * f.rightMulMapGNS htr b₁ :=
  f.rightMulMapGNS_mul htr b₁ b₂

theorem tracial_left_right_commute
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (a b : A) :
    Commute (f.gnsStarAlgHom a) (f.rightMulMapGNS htr b) :=
  f.left_rightMulMapGNS_commute htr a b

theorem tracial_right_star_adjoint
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (b : A) :
    f.rightMulMapGNS htr (star b) = star (f.rightMulMapGNS htr b) :=
  (f.rightMulMapGNS_star htr b).symm

theorem tracial_right_one
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    f.rightMulMapGNS htr 1 = 1 := by
  refine gns_completion_ext fun a => ?_
  rw [rightMulMapGNS_apply_gnsVector f htr 1 a, mul_one]
  rfl

theorem tracial_right_zero
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    f.rightMulMapGNS htr 0 = 0 := by
  refine gns_completion_ext fun a => ?_
  rw [rightMulMapGNS_apply_gnsVector f htr 0 a, mul_zero]
  change ((0 : f.PreGNS) : f.GNS) = 0
  exact UniformSpace.Completion.coe_zero

theorem tracial_right_add
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (b₁ b₂ : A) :
    f.rightMulMapGNS htr (b₁ + b₂) =
      f.rightMulMapGNS htr b₁ + f.rightMulMapGNS htr b₂ := by
  refine gns_completion_ext fun a => ?_
  rw [add_apply,
    rightMulMapGNS_apply_gnsVector f htr (b₁ + b₂) a,
    rightMulMapGNS_apply_gnsVector f htr b₁ a,
    rightMulMapGNS_apply_gnsVector f htr b₂ a,
    mul_add, map_add, UniformSpace.Completion.coe_add]

theorem tracial_right_smul
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (c : ℂ) (b : A) :
    f.rightMulMapGNS htr (c • b) = c • f.rightMulMapGNS htr b := by
  refine gns_completion_ext fun a => ?_
  rw [smul_apply,
    rightMulMapGNS_apply_gnsVector f htr (c • b) a,
    rightMulMapGNS_apply_gnsVector f htr b a,
    mul_smul_comm, map_smul, UniformSpace.Completion.coe_smul]

/-- Non-unital `*`-homomorphism `Aᵐᵒᵖ →⋆ₙₐ[ℂ] B(f.GNS)` supplying the right action for a
tracial positive linear functional `f`. -/
def rightMulNonUnitalStarAlgHom
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    Aᵐᵒᵖ →⋆ₙₐ[ℂ] (f.GNS →L[ℂ] f.GNS) where
  toFun b := f.rightMulMapGNS htr b.unop
  map_smul' c b := tracial_right_smul f htr c b.unop
  map_zero' := tracial_right_zero f htr
  map_add' b₁ b₂ := tracial_right_add f htr b₁.unop b₂.unop
  map_mul' b₁ b₂ := by
    change f.rightMulMapGNS htr (b₂.unop * b₁.unop) =
      f.rightMulMapGNS htr b₁.unop * f.rightMulMapGNS htr b₂.unop
    exact tracial_right_anti_mul f htr b₂.unop b₁.unop
  map_star' b := tracial_right_star_adjoint f htr b.unop

/-- Unital `*`-homomorphism `Aᵐᵒᵖ →⋆ₐ[ℂ] B(f.GNS)` supplying the right action for a tracial
positive linear functional `f`. -/
def rightMulStarAlgHom
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    Aᵐᵒᵖ →⋆ₐ[ℂ] (f.GNS →L[ℂ] f.GNS) where
  toFun b := f.rightMulMapGNS htr b.unop
  map_one' := tracial_right_one f htr
  map_mul' b₁ b₂ := by
    change f.rightMulMapGNS htr (b₂.unop * b₁.unop) =
      f.rightMulMapGNS htr b₁.unop * f.rightMulMapGNS htr b₂.unop
    exact tracial_right_anti_mul f htr b₂.unop b₁.unop
  map_zero' := tracial_right_zero f htr
  map_add' b₁ b₂ := tracial_right_add f htr b₁.unop b₂.unop
  commutes' c := by
    change f.rightMulMapGNS htr (algebraMap ℂ A c) = algebraMap ℂ (f.GNS →L[ℂ] f.GNS) c
    rw [Algebra.algebraMap_eq_smul_one, tracial_right_smul f htr c 1, tracial_right_one f htr]
    exact (Algebra.algebraMap_eq_smul_one c).symm
  map_star' b := tracial_right_star_adjoint f htr b.unop

/-- The tracial GNS Hilbert `A`-`A` correspondence (`L²(A, f)` with left multiplication `π_f`
and bounded right multiplication `ρ_f`). -/
def tracialGNS_identityCorrespondence
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    HilbertCorrespondence.{u, u, u} A A :=
  HilbertCorrespondence.mk
    f.GNS
    f.gnsStarAlgHom
    (rightMulStarAlgHom f htr)
    (fun a b => tracial_left_right_commute f htr a b)

/-- Carrier type synonym for `f.GNS` exposing `[Module A]` and `[Module Aᵐᵒᵖ]` with
`[SMulCommClass A Aᵐᵒᵖ]` without creating typeclass diamonds on `f.GNS`. -/
def TracialGNSCarrier
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (f : A →ₚ[ℂ] ℂ) (_htr : ∀ x y : A, f (x * y) = f (y * x)) : Type u :=
  f.GNS

instance instNormedAddCommGroupTracialGNSCarrier
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    NormedAddCommGroup (TracialGNSCarrier f htr) :=
  inferInstanceAs (NormedAddCommGroup f.GNS)

instance instInnerProductSpaceTracialGNSCarrier
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    InnerProductSpace ℂ (TracialGNSCarrier f htr) :=
  inferInstanceAs (InnerProductSpace ℂ f.GNS)

instance instCompleteSpaceTracialGNSCarrier
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    CompleteSpace (TracialGNSCarrier f htr) :=
  inferInstanceAs (CompleteSpace f.GNS)

instance instModuleLeftTracialGNSCarrier
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    Module A (TracialGNSCarrier f htr) where
  smul a x := f.gnsStarAlgHom a x
  one_smul x := by
    change f.gnsStarAlgHom 1 (show f.GNS from x) = x
    rw [map_one]
    rfl
  mul_smul a₁ a₂ x := by
    change f.gnsStarAlgHom (a₁ * a₂) (show f.GNS from x) =
      f.gnsStarAlgHom a₁ (f.gnsStarAlgHom a₂ (show f.GNS from x))
    rw [map_mul]
    rfl
  smul_zero a := map_zero (f.gnsStarAlgHom a)
  smul_add a x y := map_add (f.gnsStarAlgHom a) x y
  add_smul a₁ a₂ x := by
    change f.gnsStarAlgHom (a₁ + a₂) (show f.GNS from x) =
      f.gnsStarAlgHom a₁ (show f.GNS from x) + f.gnsStarAlgHom a₂ (show f.GNS from x)
    rw [map_add]
    rfl
  zero_smul x := by
    change f.gnsStarAlgHom 0 (show f.GNS from x) = 0
    rw [map_zero]
    rfl

instance instModuleRightTracialGNSCarrier
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    Module Aᵐᵒᵖ (TracialGNSCarrier f htr) where
  smul b x := rightMulStarAlgHom f htr b x
  one_smul x := by
    change rightMulStarAlgHom f htr 1 (show f.GNS from x) = x
    rw [map_one]
    rfl
  mul_smul b₁ b₂ x := by
    change rightMulStarAlgHom f htr (b₁ * b₂) (show f.GNS from x) =
      rightMulStarAlgHom f htr b₁ (rightMulStarAlgHom f htr b₂ (show f.GNS from x))
    rw [map_mul]
    rfl
  smul_zero b := map_zero (rightMulStarAlgHom f htr b)
  smul_add b x y := map_add (rightMulStarAlgHom f htr b) x y
  add_smul b₁ b₂ x := by
    change rightMulStarAlgHom f htr (b₁ + b₂) (show f.GNS from x) =
      rightMulStarAlgHom f htr b₁ (show f.GNS from x) +
        rightMulStarAlgHom f htr b₂ (show f.GNS from x)
    rw [map_add]
    rfl
  zero_smul x := by
    change rightMulStarAlgHom f htr 0 (show f.GNS from x) = 0
    rw [map_zero]
    rfl

instance instSMulCommClassTracialGNSCarrier
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) :
    SMulCommClass A Aᵐᵒᵖ (TracialGNSCarrier f htr) where
  smul_comm a b x := by
    change f.gnsStarAlgHom a (rightMulStarAlgHom f htr b x) =
      rightMulStarAlgHom f htr b (f.gnsStarAlgHom a x)
    exact congrArg (fun T : f.GNS →L[ℂ] f.GNS => T x) (tracial_left_right_commute f htr a b.unop).eq

/-- Canonical cyclic vector `[(1 : A)]` in the Mathlib GNS Hilbert space `f.GNS`. -/
def tracialGNS_cyclicVector (f : A →ₚ[ℂ] ℂ) : f.GNS :=
  ((f.toPreGNS 1 : f.PreGNS) : f.GNS)

theorem tracialGNS_rightAction_cyclicVector
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (b : A) :
    rightMulStarAlgHom f htr (MulOpposite.op b) (tracialGNS_cyclicVector f) =
      f.gnsStarAlgHom b (tracialGNS_cyclicVector f) := by
  change f.rightMulMapGNS htr b ((f.toPreGNS 1 : f.PreGNS) : f.GNS) =
    (f.leftMulMapPreGNS b).completion ((f.toPreGNS 1 : f.PreGNS) : f.GNS)
  rw [rightMulMapGNS_apply_gnsVector f htr b 1, one_mul,
    ContinuousLinearMap.completion_apply_coe]
  change ((f.toPreGNS b : f.PreGNS) : f.GNS) =
    ((f.toPreGNS (b * 1) : f.PreGNS) : f.GNS)
  rw [mul_one]

theorem tracialGNS_cyclic_expectation
    (f : A →ₚ[ℂ] ℂ) (htr : ∀ x y : A, f (x * y) = f (y * x)) (a b : A) :
    ⟪tracialGNS_cyclicVector f,
      (tracialGNS_identityCorrespondence f htr).leftRep a
        ((tracialGNS_identityCorrespondence f htr).rightRep (MulOpposite.op b)
          (tracialGNS_cyclicVector f))⟫_ℂ = f (a * b) := by
  change ⟪((f.toPreGNS 1 : f.PreGNS) : f.GNS), f.gnsStarAlgHom a
      (rightMulStarAlgHom f htr (MulOpposite.op b) (tracialGNS_cyclicVector f))⟫_ℂ = f (a * b)
  rw [tracialGNS_rightAction_cyclicVector f htr b]
  have hact : f.gnsStarAlgHom a (f.gnsStarAlgHom b (tracialGNS_cyclicVector f)) =
      ((f.toPreGNS (a * b) : f.PreGNS) : f.GNS) := by
    change (f.gnsStarAlgHom a * f.gnsStarAlgHom b) ((f.toPreGNS 1 : f.PreGNS) : f.GNS) = _
    rw [← map_mul (f.gnsStarAlgHom)]
    change (f.leftMulMapPreGNS (a * b)).completion ((f.toPreGNS 1 : f.PreGNS) : f.GNS) = _
    rw [ContinuousLinearMap.completion_apply_coe]
    change ((f.toPreGNS (a * b * 1) : f.PreGNS) : f.GNS) = _
    rw [mul_one]
  rw [hact, UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
  rw [PositiveLinearMap.ofPreGNS_toPreGNS, PositiveLinearMap.ofPreGNS_toPreGNS, star_one, one_mul]

private theorem gns_norm_coe_sq (f : A →ₚ[ℂ] ℂ) (a : A) :
    ‖((f.toPreGNS a : f.PreGNS) : f.GNS)‖ ^ 2 = (f (star a * a)).re := by
  have hn : ‖((f.toPreGNS a : f.PreGNS) : f.GNS)‖ = ‖f.toPreGNS a‖ :=
    UniformSpace.Completion.norm_coe (f.toPreGNS a)
  rw [hn]
  have hsq : (‖f.toPreGNS a‖ ^ 2 : ℂ) = f (star a * a) := by
    simpa [PositiveLinearMap.ofPreGNS_toPreGNS] using
      PositiveLinearMap.preGNS_norm_sq f (f.toPreGNS a)
  exact_mod_cast congrArg Complex.re hsq

end GenericTracial

section NonTracialCounterexample

@[reducible] private def NonTracialMat : Type 0 := CStarMatrix (Fin 2) (Fin 2) ℂ

private def e00Linear : NonTracialMat →ₗ[ℂ] ℂ where
  toFun M := M 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem e00_nonneg {M : NonTracialMat} (hM : 0 ≤ M) : 0 ≤ e00Linear M := by
  rw [StarOrderedRing.nonneg_iff] at hM
  refine AddSubmonoid.closure_induction (s := Set.range fun X : NonTracialMat => star X * X)
    (fun _ h => by
      rcases h with ⟨X, rfl⟩
      change 0 ≤ (star X * X) 0 0
      have hmul : (star X * X) 0 0 = ∑ k : Fin 2, star (X k 0) * X k 0 := by
        change (Matrix.conjTranspose (CStarMatrix.ofMatrix.symm X) *
            CStarMatrix.ofMatrix.symm X) 0 0 = _
        simp [Matrix.mul_apply]
      rw [hmul]
      exact Finset.sum_nonneg fun k _ => star_mul_self_nonneg (X k 0))
    (by simp [e00Linear])
    (fun X Y _ _ hX hY => by rw [map_add]; exact add_nonneg hX hY)
    hM

/-- Non-tracial pure vector state `M ↦ M 0 0` on `M₂(ℂ)` (`CStarMatrix (Fin 2) (Fin 2) ℂ`). -/
def nonTracialE00State : NonTracialMat →ₚ[ℂ] ℂ where
  toLinearMap := e00Linear
  monotone' M N hMN := by
    change e00Linear M ≤ e00Linear N
    rw [← sub_nonneg, ← e00Linear.map_sub]
    exact e00_nonneg (sub_nonneg.mpr hMN)

private def matE01 : NonTracialMat :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)

private def matE10 : NonTracialMat :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0)

private def toE00GNS (a : NonTracialMat) : nonTracialE00State.GNS :=
  ((nonTracialE00State.toPreGNS a : nonTracialE00State.PreGNS) : nonTracialE00State.GNS)

/-- Explicit obstruction witness showing why `E3b` Route (i) requires traciality:
for the non-tracial state `nonTracialE00State` on `M₂(ℂ)`, `E₀₁` vanishes in `L²(M₂(ℂ), ω)`
(`‖[E₀₁]‖ = 0`), while `E₀₁ * E₁₀ = E₀₀` has norm `1`, so right multiplication by `E₁₀` does
not even descend as a linear map on the GNS quotient. -/
theorem nonTracial_rightMul_unbounded_witness :
    nonTracialE00State (matE01 * matE10) ≠ nonTracialE00State (matE10 * matE01) ∧
      toE00GNS matE01 = 0 ∧
      toE00GNS (matE01 * matE10) ≠ 0 ∧
      ¬ ∃ R : nonTracialE00State.GNS →ₗ[ℂ] nonTracialE00State.GNS,
        ∀ a : NonTracialMat, R (toE00GNS a) = toE00GNS (a * matE10) := by
  have hprod01 : matE01 * matE10 =
      CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0) := by
    ext i j
    change (CStarMatrix.ofMatrix.symm matE01 * CStarMatrix.ofMatrix.symm matE10) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [matE01, matE10, Matrix.mul_apply]
  have hprod10 : matE10 * matE01 =
      CStarMatrix.ofMatrix (Matrix.of fun i j => if i = 1 ∧ j = 1 then 1 else 0) := by
    ext i j
    change (CStarMatrix.ofMatrix.symm matE10 * CStarMatrix.ofMatrix.symm matE01) i j = _
    fin_cases i <;> fin_cases j <;>
      simp [matE01, matE10, Matrix.mul_apply]
  have hnt : nonTracialE00State (matE01 * matE10) ≠ nonTracialE00State (matE10 * matE01) := by
    rw [hprod01, hprod10]
    change (1 : ℂ) ≠ 0
    exact one_ne_zero
  have hzero : toE00GNS matE01 = 0 := by
    rw [← norm_eq_zero]
    refine sq_eq_zero_iff.mp ?_
    rw [show toE00GNS matE01 =
        ((nonTracialE00State.toPreGNS matE01 : nonTracialE00State.PreGNS) :
          nonTracialE00State.GNS) from rfl,
      gns_norm_coe_sq]
    have hinner : nonTracialE00State (star matE01 * matE01) = 0 := by
      change (Matrix.conjTranspose (CStarMatrix.ofMatrix.symm matE01) *
          CStarMatrix.ofMatrix.symm matE01) 0 0 = 0
      simp [matE01, Matrix.mul_apply]
    rw [hinner]
    simp
  have hnonzero : toE00GNS (matE01 * matE10) ≠ 0 := by
    intro h0
    have hn : ‖toE00GNS (matE01 * matE10)‖ ^ 2 = 0 := by
      rw [h0, norm_zero, zero_pow (by norm_num)]
    rw [show toE00GNS (matE01 * matE10) =
        ((nonTracialE00State.toPreGNS (matE01 * matE10) : nonTracialE00State.PreGNS) :
          nonTracialE00State.GNS) from rfl,
      gns_norm_coe_sq] at hn
    have hinner : nonTracialE00State (star (matE01 * matE10) * (matE01 * matE10)) = 1 := by
      rw [hprod01]
      change (Matrix.conjTranspose
            (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℂ) else 0) *
          Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (1 : ℂ) else 0) 0 0 = 1
      simp [Matrix.mul_apply]
    rw [hinner] at hn
    norm_num at hn
  refine ⟨hnt, hzero, hnonzero, ?_⟩
  rintro ⟨R, hR⟩
  have hbad := hR matE01
  rw [hzero, R.map_zero] at hbad
  exact hnonzero hbad.symm

end NonTracialCounterexample

end TracialGNSRoute

/-! =========================================================================
    7. E3b Route (ii): Haagerup Standard Form `(M, H, J, P)`, Concrete `M_n(ℂ)`, & T17
    ========================================================================= -/

section StandardFormRoute

/-- Anti-unitary involution on a complex Hilbert space `H`: extends
`InfoGeometry.Modular.TomitaCommutantDuality.AntiLinearInvolution H` with anti-unitarity
`⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ`. -/
def AntiUnitaryInvolution (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type u :=
  { toAntiLinear : InfoGeometry.Modular.TomitaCommutantDuality.AntiLinearInvolution H //
    ∀ x y : H, ⟪toAntiLinear x, toAntiLinear y⟫_ℂ = ⟪y, x⟫_ℂ }

namespace AntiUnitaryInvolution

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[reducible] def mk (toAntiLinear : InfoGeometry.Modular.TomitaCommutantDuality.AntiLinearInvolution H)
    (inner_conj' : ∀ x y : H, ⟪toAntiLinear x, toAntiLinear y⟫_ℂ = ⟪y, x⟫_ℂ) :
    AntiUnitaryInvolution H :=
  ⟨toAntiLinear, inner_conj'⟩

@[reducible] def toAntiLinear (J : AntiUnitaryInvolution H) :
    InfoGeometry.Modular.TomitaCommutantDuality.AntiLinearInvolution H :=
  J.1

theorem inner_conj' (J : AntiUnitaryInvolution H) (x y : H) :
    ⟪J.toAntiLinear x, J.toAntiLinear y⟫_ℂ = ⟪y, x⟫_ℂ :=
  J.2 x y

instance : CoeFun (AntiUnitaryInvolution H) (fun _ => H → H) where
  coe J := J.toAntiLinear

@[simp] theorem apply_toAntiLinear (J : AntiUnitaryInvolution H) (x : H) :
    J.toAntiLinear x = J x := rfl

theorem involutive (J : AntiUnitaryInvolution H) (x : H) : J (J x) = x :=
  J.toAntiLinear.involutive' x

theorem map_add (J : AntiUnitaryInvolution H) (x y : H) : J (x + y) = J x + J y :=
  J.toAntiLinear.map_add' x y

theorem map_smul (J : AntiUnitaryInvolution H) (c : ℂ) (x : H) :
    J (c • x) = star c • J x :=
  J.toAntiLinear.map_smul' c x

theorem map_zero (J : AntiUnitaryInvolution H) : J 0 = 0 := by
  have h := J.map_smul 0 0
  simpa using h

theorem inner_conj (J : AntiUnitaryInvolution H) (x y : H) :
    ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ :=
  J.inner_conj' x y

theorem norm_map (J : AntiUnitaryInvolution H) (x : H) : ‖J x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 : (‖J x‖ ^ 2 : ℂ) = ⟪J x, J x⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (J x)).symm
  have h2 : (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
  have h12 : (‖J x‖ ^ 2 : ℂ) = (‖x‖ ^ 2 : ℂ) := by
    rw [h1, J.inner_conj x x, h2]
  exact_mod_cast h12

/-- Bounded modular conjugation `Ad_J(T) = J ∘ T ∘ J` on `H →L[ℂ] H`. -/
def AdJCLM (J : AntiUnitaryInvolution H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun x => J (T (J x))
      map_add' := fun x y => by
        rw [J.map_add, T.map_add, J.map_add]
      map_smul' := fun c x => by
        rw [J.map_smul, T.map_smul, J.map_smul, star_star]
        rfl }
    ‖T‖
    (fun x => by
      change ‖J (T (J x))‖ ≤ ‖T‖ * ‖x‖
      rw [J.norm_map, ← J.norm_map x]
      exact T.le_opNorm (J x))

@[simp] theorem AdJCLM_apply (J : AntiUnitaryInvolution H) (T : H →L[ℂ] H) (x : H) :
    AdJCLM J T x = J (T (J x)) := rfl

theorem AdJCLM_eq_AdJ (J : AntiUnitaryInvolution H) (T : H →L[ℂ] H) (x : H) :
    AdJCLM J T x = InfoGeometry.Modular.TomitaCommutantDuality.AdJ J.toAntiLinear T.toLinearMap x :=
  rfl

@[simp] theorem AdJCLM_involutive (J : AntiUnitaryInvolution H) (T : H →L[ℂ] H) :
    AdJCLM J (AdJCLM J T) = T := by
  ext x
  change J (J (T (J (J x)))) = T x
  rw [J.involutive, J.involutive]

@[simp] theorem AdJCLM_one (J : AntiUnitaryInvolution H) :
    AdJCLM J (1 : H →L[ℂ] H) = 1 := by
  ext x
  change J (J x) = x
  exact J.involutive x

@[simp] theorem AdJCLM_zero (J : AntiUnitaryInvolution H) :
    AdJCLM J (0 : H →L[ℂ] H) = 0 := by
  ext x
  change J 0 = 0
  exact J.map_zero

@[simp] theorem AdJCLM_add (J : AntiUnitaryInvolution H) (S T : H →L[ℂ] H) :
    AdJCLM J (S + T) = AdJCLM J S + AdJCLM J T := by
  ext x
  change J (S (J x) + T (J x)) = J (S (J x)) + J (T (J x))
  exact J.map_add _ _

@[simp] theorem AdJCLM_comp (J : AntiUnitaryInvolution H) (S T : H →L[ℂ] H) :
    AdJCLM J (S * T) = AdJCLM J S * AdJCLM J T := by
  ext x
  change J (S (T (J x))) = J (S (J (J (T (J x)))))
  rw [J.involutive]

@[simp] theorem AdJCLM_smul (J : AntiUnitaryInvolution H) (c : ℂ) (T : H →L[ℂ] H) :
    AdJCLM J (c • T) = star c • AdJCLM J T := by
  ext x
  change J (c • T (J x)) = star c • J (T (J x))
  exact J.map_smul c _

@[simp] theorem AdJCLM_star [CompleteSpace H] (J : AntiUnitaryInvolution H) (T : H →L[ℂ] H) :
    AdJCLM J (star T) = star (AdJCLM J T) := by
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint (A := AdJCLM J T),
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint]
  change ⟪y, J (T.adjoint (J x))⟫_ℂ = ⟪J (T (J y)), x⟫_ℂ
  calc
    ⟪y, J (T.adjoint (J x))⟫_ℂ = ⟪J (J y), J (T.adjoint (J x))⟫_ℂ := by rw [J.involutive]
    _ = ⟪T.adjoint (J x), J y⟫_ℂ := J.inner_conj _ _
    _ = ⟪J x, T (J y)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left T (J y) (J x)
    _ = ⟪J (T (J y)), J (J x)⟫_ℂ := (J.inner_conj _ _).symm
    _ = ⟪J (T (J y)), x⟫_ℂ := by rw [J.involutive]

end

end AntiUnitaryInvolution

/-- Haagerup–Tomita–Takesaki standard form `(M, H, J, P)` for a von Neumann algebra
`M : VonNeumannAlgebra H`: an anti-unitary involution `J` and self-dual positive cone `P ⊆ H`
satisfying the four Haagerup axioms:
1. `J M J = M'` (`J_conj_mem_commutant` and `J_conj_commutant_mem`);
2. `J z J = z^*` for central elements `z ∈ M ∩ M'`;
3. `J ξ = ξ` for all `ξ ∈ P`;
4. `a (J a J) P ⊆ P` for all `a ∈ M`, with `P` self-dual (`η ∈ P ↔ ∀ ξ ∈ P, 0 ≤ ⟪ξ, η⟫_ℂ`). -/
def HaagerupStandardForm
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) : Type u :=
  { d : AntiUnitaryInvolution H × Set H //
    (∀ T ∈ M, AntiUnitaryInvolution.AdJCLM d.1 T ∈ M.commutant) ∧
    (∀ S ∈ M.commutant, AntiUnitaryInvolution.AdJCLM d.1 S ∈ M) ∧
    (∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant →
      AntiUnitaryInvolution.AdJCLM d.1 z = star z) ∧
    (∀ ξ ∈ d.2, d.1 ξ = ξ) ∧
    (∀ a : H →L[ℂ] H, a ∈ M → ∀ ξ ∈ d.2,
      (a * AntiUnitaryInvolution.AdJCLM d.1 a) ξ ∈ d.2) ∧
    (∀ η : H, η ∈ d.2 ↔ ∀ ξ ∈ d.2, (0 : ℂ) ≤ ⟪ξ, η⟫_ℂ) }

namespace HaagerupStandardForm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[reducible] def mk {M : VonNeumannAlgebra H}
    (J : AntiUnitaryInvolution H)
    (P : Set H)
    (J_conj_mem_commutant : ∀ T ∈ M, AntiUnitaryInvolution.AdJCLM J T ∈ M.commutant)
    (J_conj_commutant_mem : ∀ S ∈ M.commutant, AntiUnitaryInvolution.AdJCLM J S ∈ M)
    (J_center_star : ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant →
      AntiUnitaryInvolution.AdJCLM J z = star z)
    (J_fix_cone : ∀ ξ ∈ P, J ξ = ξ)
    (cone_invariant : ∀ a : H →L[ℂ] H, a ∈ M → ∀ ξ ∈ P,
      (a * AntiUnitaryInvolution.AdJCLM J a) ξ ∈ P)
    (cone_selfDual : ∀ η : H, η ∈ P ↔ ∀ ξ ∈ P, (0 : ℂ) ≤ ⟪ξ, η⟫_ℂ) :
    HaagerupStandardForm M :=
  ⟨(J, P), J_conj_mem_commutant, J_conj_commutant_mem, J_center_star,
    J_fix_cone, cone_invariant, cone_selfDual⟩

@[reducible] def J {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) : AntiUnitaryInvolution H :=
  sf.1.1

@[reducible] def P {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) : Set H :=
  sf.1.2

theorem J_conj_mem_commutant {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    ∀ T ∈ M, AntiUnitaryInvolution.AdJCLM sf.J T ∈ M.commutant :=
  sf.2.1

theorem J_conj_commutant_mem {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    ∀ S ∈ M.commutant, AntiUnitaryInvolution.AdJCLM sf.J S ∈ M :=
  sf.2.2.1

theorem J_center_star {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    ∀ z : H →L[ℂ] H, z ∈ M → z ∈ M.commutant →
      AntiUnitaryInvolution.AdJCLM sf.J z = star z :=
  sf.2.2.2.1

theorem J_fix_cone {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    ∀ ξ ∈ sf.P, sf.J ξ = ξ :=
  sf.2.2.2.2.1

theorem cone_invariant {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    ∀ a : H →L[ℂ] H, a ∈ M → ∀ ξ ∈ sf.P,
      (a * AntiUnitaryInvolution.AdJCLM sf.J a) ξ ∈ sf.P :=
  sf.2.2.2.2.2.1

theorem cone_selfDual {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    ∀ η : H, η ∈ sf.P ↔ ∀ ξ ∈ sf.P, (0 : ℂ) ≤ ⟪ξ, η⟫_ℂ :=
  sf.2.2.2.2.2.2

end HaagerupStandardForm

section GenericStandardForm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem HaagerupStandardForm.J_conj_image_eq_commutant
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    Set.image (AntiUnitaryInvolution.AdJCLM sf.J) (M : Set (H →L[ℂ] H)) =
      (M.commutant : Set (H →L[ℂ] H)) := by
  ext S
  refine ⟨?_, fun hS => ⟨AntiUnitaryInvolution.AdJCLM sf.J S, sf.J_conj_commutant_mem S hS,
    AntiUnitaryInvolution.AdJCLM_involutive sf.J S⟩⟩
  rintro ⟨T, hT, rfl⟩
  exact sf.J_conj_mem_commutant T hT

/-- Right modular action `b ↦ J b^* J` on `H` for a standard form `(M, H, J, P)`, as an
element of `M.commutant`. -/
def standardForm_rightAction {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M)
    (b : M.toStarSubalgebra) : H →L[ℂ] H :=
  AntiUnitaryInvolution.AdJCLM sf.J (star (b : H →L[ℂ] H))

theorem standardForm_rightAction_mem_commutant {M : VonNeumannAlgebra H}
    (sf : HaagerupStandardForm M) (b : M.toStarSubalgebra) :
    standardForm_rightAction sf b ∈ M.commutant :=
  sf.J_conj_mem_commutant (star (b : H →L[ℂ] H)) (star_mem b.2)

/-- Unital `*`-homomorphism `Mᵐᵒᵖ →⋆ₐ[ℂ] B(H)` defined by `op b ↦ J b^* J`, supplying the
canonical right action of `M` on `H` in Haagerup standard form (`E3b` Route (ii)). -/
def standardForm_rightRep {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    M.toStarSubalgebraᵐᵒᵖ →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun b := standardForm_rightAction sf b.unop
  map_one' := by
    simp [standardForm_rightAction]
  map_mul' b₁ b₂ := by
    dsimp [standardForm_rightAction]
    change AntiUnitaryInvolution.AdJCLM sf.J (star ((b₂.unop : H →L[ℂ] H) * (b₁.unop : H →L[ℂ] H))) =
      AntiUnitaryInvolution.AdJCLM sf.J (star (b₁.unop : H →L[ℂ] H)) *
        AntiUnitaryInvolution.AdJCLM sf.J (star (b₂.unop : H →L[ℂ] H))
    rw [star_mul, AntiUnitaryInvolution.AdJCLM_comp]
  map_zero' := by
    simp [standardForm_rightAction]
  map_add' b₁ b₂ := by
    dsimp [standardForm_rightAction]
    change AntiUnitaryInvolution.AdJCLM sf.J (star ((b₁.unop : H →L[ℂ] H) + (b₂.unop : H →L[ℂ] H))) =
      AntiUnitaryInvolution.AdJCLM sf.J (star (b₁.unop : H →L[ℂ] H)) +
        AntiUnitaryInvolution.AdJCLM sf.J (star (b₂.unop : H →L[ℂ] H))
    rw [star_add, AntiUnitaryInvolution.AdJCLM_add]
  commutes' c := by
    dsimp [standardForm_rightAction]
    change AntiUnitaryInvolution.AdJCLM sf.J (star (c • (1 : H →L[ℂ] H))) =
      algebraMap ℂ (H →L[ℂ] H) c
    rw [star_smul, star_one, AntiUnitaryInvolution.AdJCLM_smul,
      AntiUnitaryInvolution.AdJCLM_one, star_star]
    exact (Algebra.algebraMap_eq_smul_one c).symm
  map_star' b := by
    dsimp [standardForm_rightAction]
    change AntiUnitaryInvolution.AdJCLM sf.J (star (star (b.unop : H →L[ℂ] H))) =
      star (AntiUnitaryInvolution.AdJCLM sf.J (star (b.unop : H →L[ℂ] H)))
    exact AntiUnitaryInvolution.AdJCLM_star sf.J (star (b.unop : H →L[ℂ] H))

theorem standardForm_left_right_commute {M : VonNeumannAlgebra H}
    (sf : HaagerupStandardForm M) (a b : M.toStarSubalgebra) :
    Commute (M.toStarSubalgebra.subtype a)
      (standardForm_rightRep sf (MulOpposite.op b)) := by
  have hmem := standardForm_rightAction_mem_commutant sf b
  rw [VonNeumannAlgebra.mem_commutant_iff] at hmem
  exact hmem a.1 a.2

/-- The standard-form identity `M`-`M` `HilbertCorrespondence` `(H, id, b ↦ J b^* J)`. -/
def standardForm_identityCorrespondence {M : VonNeumannAlgebra H}
    (sf : HaagerupStandardForm M) :
    HilbertCorrespondence.{u, u, u} M.toStarSubalgebra M.toStarSubalgebra :=
  HilbertCorrespondence.mk
    H
    M.toStarSubalgebra.subtype
    (standardForm_rightRep sf)
    (fun a b => standardForm_left_right_commute sf a b)

private theorem isNormalVNaMap_subtype (M : VonNeumannAlgebra H) :
    IsNormalVNaMap M M.toStarSubalgebra.subtype := by
  intro R x y
  let : TopologicalSpace M.toStarSubalgebra :=
    TopologicalSpace.induced
      (fun a : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (a : H →L[ℂ] H))
      inferInstance
  have hcont : Continuous (fun a : M.toStarSubalgebra =>
      ⟪x, ContinuousLinearMapWOT.ofCLM (a : H →L[ℂ] H) y⟫_ℂ) :=
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_induced_dom) y x
  exact hcont.continuousOn

private theorem isNormalVNaMap_standardForm_right {M : VonNeumannAlgebra H}
    (sf : HaagerupStandardForm M) :
    IsNormalVNaMap M (fun b => standardForm_rightRep sf (MulOpposite.op b)) := by
  intro R x y
  let : TopologicalSpace M.toStarSubalgebra :=
    TopologicalSpace.induced
      (fun a : M.toStarSubalgebra => ContinuousLinearMapWOT.ofCLM (a : H →L[ℂ] H))
      inferInstance
  have heq : (fun b : M.toStarSubalgebra =>
        ⟪x, standardForm_rightRep sf (MulOpposite.op b) y⟫_ℂ) =
      (fun b : M.toStarSubalgebra =>
        ⟪sf.J y, ContinuousLinearMapWOT.ofCLM (b : H →L[ℂ] H) (sf.J x)⟫_ℂ) := by
    funext b
    change ⟪x, sf.J (star (b : H →L[ℂ] H) (sf.J y))⟫_ℂ = ⟪sf.J y, (b : H →L[ℂ] H) (sf.J x)⟫_ℂ
    calc
      ⟪x, sf.J (star (b : H →L[ℂ] H) (sf.J y))⟫_ℂ
          = ⟪sf.J (sf.J x), sf.J (star (b : H →L[ℂ] H) (sf.J y))⟫_ℂ := by rw [sf.J.involutive]
      _ = ⟪star (b : H →L[ℂ] H) (sf.J y), sf.J x⟫_ℂ := sf.J.inner_conj _ _
      _ = ⟪(b : H →L[ℂ] H).adjoint (sf.J y), sf.J x⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪sf.J y, (b : H →L[ℂ] H) (sf.J x)⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (b : H →L[ℂ] H) (sf.J x) (sf.J y)
  rw [heq]
  exact ((ContinuousLinearMapWOT.continuous_inner_apply continuous_induced_dom) (sf.J x) (sf.J y)).continuousOn

/-- The standard-form identity `M`-`M` `VNaCorrespondence` with verified WOT-normal left and
right actions (`E3b` Route (ii)). -/
def standardForm_vnaCorrespondence {M : VonNeumannAlgebra H}
    (sf : HaagerupStandardForm M) :
    VNaCorrespondence M M :=
  VNaCorrespondence.mk
    (standardForm_identityCorrespondence sf)
    (isNormalVNaMap_subtype M)
    (isNormalVNaMap_standardForm_right sf)

theorem standardForm_rightRep_range_eq_commutant {M : VonNeumannAlgebra H}
    (sf : HaagerupStandardForm M) :
    Set.range (standardForm_rightRep sf) = (M.commutant : Set (H →L[ℂ] H)) := by
  ext S
  refine ⟨?_, fun hS => ?_⟩
  · rintro ⟨b, rfl⟩
    exact standardForm_rightAction_mem_commutant sf b.unop
  · have hT : star (AntiUnitaryInvolution.AdJCLM sf.J S) ∈ M :=
      star_mem (sf.J_conj_commutant_mem S hS)
    refine ⟨MulOpposite.op ⟨star (AntiUnitaryInvolution.AdJCLM sf.J S), hT⟩, ?_⟩
    change AntiUnitaryInvolution.AdJCLM sf.J (star (star (AntiUnitaryInvolution.AdJCLM sf.J S))) = S
    rw [star_star, AntiUnitaryInvolution.AdJCLM_involutive]

/-- Carrier type synonym for `H` exposing `[Module M.toStarSubalgebra]` and
`[Module M.toStarSubalgebraᵐᵒᵖ]` with `[SMulCommClass]` induced by `HaagerupStandardForm M`. -/
def StandardFormCarrier {M : VonNeumannAlgebra H} (_sf : HaagerupStandardForm M) : Type u :=
  H

instance instNormedAddCommGroupStandardFormCarrier
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    NormedAddCommGroup (StandardFormCarrier sf) :=
  inferInstanceAs (NormedAddCommGroup H)

instance instInnerProductSpaceStandardFormCarrier
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    InnerProductSpace ℂ (StandardFormCarrier sf) :=
  inferInstanceAs (InnerProductSpace ℂ H)

instance instCompleteSpaceStandardFormCarrier
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    CompleteSpace (StandardFormCarrier sf) :=
  inferInstanceAs (CompleteSpace H)

instance instModuleLeftStandardFormCarrier
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    Module M.toStarSubalgebra (StandardFormCarrier sf) where
  smul a x := (a : H →L[ℂ] H) x
  one_smul x := by
    change (1 : H →L[ℂ] H) (show H from x) = x
    rfl
  mul_smul a₁ a₂ x := by
    change ((a₁ : H →L[ℂ] H) * (a₂ : H →L[ℂ] H)) (show H from x) =
      (a₁ : H →L[ℂ] H) ((a₂ : H →L[ℂ] H) (show H from x))
    rfl
  smul_zero a := (a : H →L[ℂ] H).map_zero
  smul_add a x y := (a : H →L[ℂ] H).map_add x y
  add_smul a₁ a₂ x := by
    change ((a₁ : H →L[ℂ] H) + (a₂ : H →L[ℂ] H)) (show H from x) = _
    rfl
  zero_smul x := by
    change (0 : H →L[ℂ] H) (show H from x) = 0
    rfl

instance instModuleRightStandardFormCarrier
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    Module M.toStarSubalgebraᵐᵒᵖ (StandardFormCarrier sf) where
  smul b x := standardForm_rightRep sf b x
  one_smul x := by
    change standardForm_rightRep sf 1 (show H from x) = x
    rw [map_one]
    rfl
  mul_smul b₁ b₂ x := by
    change standardForm_rightRep sf (b₁ * b₂) (show H from x) =
      standardForm_rightRep sf b₁ (standardForm_rightRep sf b₂ (show H from x))
    rw [map_mul]
    rfl
  smul_zero b := (standardForm_rightRep sf b).map_zero
  smul_add b x y := (standardForm_rightRep sf b).map_add x y
  add_smul b₁ b₂ x := by
    change standardForm_rightRep sf (b₁ + b₂) (show H from x) =
      standardForm_rightRep sf b₁ (show H from x) + standardForm_rightRep sf b₂ (show H from x)
    rw [map_add]
    rfl
  zero_smul x := by
    change standardForm_rightRep sf 0 (show H from x) = 0
    rw [map_zero]
    rfl

instance instSMulCommClassStandardFormCarrier
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M) :
    SMulCommClass M.toStarSubalgebra M.toStarSubalgebraᵐᵒᵖ (StandardFormCarrier sf) where
  smul_comm a b x := by
    change (a : H →L[ℂ] H) (standardForm_rightRep sf b x) =
      standardForm_rightRep sf b ((a : H →L[ℂ] H) x)
    exact congrArg (fun T : H →L[ℂ] H => T x)
      (standardForm_left_right_commute sf a b.unop).eq

/-- Raw-operator shadow `{ (T : H → H) | T ∈ M }` of a `VonNeumannAlgebra H` for bridging
`HaagerupStandardForm M` to `InfoGeometry.Modular.TomitaCommutantDuality.TomitaDualityData`. -/
def vnaOpSet (M : VonNeumannAlgebra H) : Set (H → H) :=
  { f | ∃ T : H →L[ℂ] H, T ∈ M ∧ (T : H → H) = f }

/-- Bridge from `HaagerupStandardForm M` to `InfoGeometry.Modular.TomitaCommutantDuality.TomitaDualityData`
when algebraic commutants of `M` are bounded (e.g. finite-dimensional `H` or `scalarVNa`). -/
theorem HaagerupStandardForm.toTomitaDualityData
    {M : VonNeumannAlgebra H} (sf : HaagerupStandardForm M)
    (hbounded : ∀ f ∈ InfoGeometry.Modular.TomitaCommutantDuality.commutant (vnaOpSet M),
      ∃ T : H →L[ℂ] H, (T : H → H) = f) :
    InfoGeometry.Modular.TomitaCommutantDuality.TomitaDualityData
      sf.J.toAntiLinear (vnaOpSet M) where
  forward_commute := by
    rintro f ⟨T, hT, rfl⟩ g hg x
    rcases hg with ⟨U, hU, rfl⟩
    have hcomm := sf.J_conj_mem_commutant T hT
    rw [VonNeumannAlgebra.mem_commutant_iff] at hcomm
    exact congrArg (fun φ : H →L[ℂ] H => φ x) (hcomm U hU).symm
  backward_span := by
    intro f hf
    obtain ⟨T, rfl⟩ := hbounded f hf
    have hTcomm : T ∈ M.commutant := by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro U hU
      ext x
      exact (hf (U : H → H) ⟨U, hU, rfl⟩ x).symm
    refine ⟨(AntiUnitaryInvolution.AdJCLM sf.J T : H → H),
      ⟨AntiUnitaryInvolution.AdJCLM sf.J T, sf.J_conj_commutant_mem T hTcomm, rfl⟩, ?_⟩
    ext x
    change T x = sf.J (sf.J (T (sf.J (sf.J x))))
    rw [sf.J.involutive, sf.J.involutive]

/-- The full `VonNeumannAlgebra ℂ` (`B(ℂ)`). -/
def scalarVNa : VonNeumannAlgebra ℂ where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := by
    ext T
    refine ⟨fun _ => trivial, fun _ S _ => ?_⟩
    refine ContinuousLinearMap.ext fun x => ?_
    have hTS : T (S x) = T 1 * (S 1 * x) := by
      have hS : S x = S 1 * x := by simpa [smul_eq_mul, mul_comm] using S.map_smul x 1
      have hT : T (S 1 * x) = T 1 * (S 1 * x) := by
        simpa [smul_eq_mul, mul_comm] using T.map_smul (S 1 * x) 1
      rw [hS, hT]
    have hST : S (T x) = S 1 * (T 1 * x) := by
      have hT : T x = T 1 * x := by simpa [smul_eq_mul, mul_comm] using T.map_smul x 1
      have hS : S (T 1 * x) = S 1 * (T 1 * x) := by
        simpa [smul_eq_mul, mul_comm] using S.map_smul (T 1 * x) 1
      rw [hT, hS]
    change S (T x) = T (S x)
    rw [hST, hTS, mul_left_comm]

/-- Canonical Haagerup standard form `(scalarVNa, ℂ, star, ℝ≥0)` on the 1-dimensional Hilbert space `ℂ`. -/
def scalarHaagerupStandardForm : HaagerupStandardForm scalarVNa :=
  HaagerupStandardForm.mk
    (AntiUnitaryInvolution.mk
      { toFun := star
        map_add' := star_add
        map_smul' := fun c x => by
          change star (c * x) = star c * star x
          exact (star_mul c x).trans (mul_comm _ _)
        involutive' := star_involutive }
      (fun x y => by
        dsimp
        change star y * star (star x) = x * star y
        rw [star_star, mul_comm]))
    { z : ℂ | 0 ≤ z }
    (fun T _ => by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro U _
      refine ContinuousLinearMap.ext fun x => ?_
      have hT : ∀ w, T w = T 1 * w := fun w => by
        simpa [smul_eq_mul, mul_comm] using T.map_smul w 1
      have hU : ∀ w, U w = U 1 * w := fun w => by
        simpa [smul_eq_mul, mul_comm] using U.map_smul w 1
      change U (star (T (star x))) = star (T (star (U x)))
      rw [hU (star (T (star x))), hT (star x), hU x, hT (star (U 1 * x)),
        star_mul, star_mul, star_star, star_star]
      ring)
    (fun _ _ => trivial)
    (fun z _ _ => by
      refine ContinuousLinearMap.ext fun x => ?_
      have hz : z x = z 1 * x := by
        have := z.map_smul x 1
        simpa [smul_eq_mul, mul_comm] using this
      have hadj : (star z) 1 = star (z 1) := by
        have h := ContinuousLinearMap.adjoint_inner_right z (1 : ℂ) (1 : ℂ)
        rw [← ContinuousLinearMap.star_eq_adjoint] at h
        simpa using h
      have hstar : (star z) x = star (z 1) * x := by
        have := (star z).map_smul x 1
        simpa [hadj, smul_eq_mul, mul_comm] using this
      change star (z (star x)) = (star z) x
      have hzs : z (star x) = z 1 * star x := by
        have := z.map_smul (star x) 1
        simpa [smul_eq_mul, mul_comm] using this
      rw [hzs, star_mul, star_star, mul_comm, hstar])
    (fun ξ hξ => by
      change star ξ = ξ
      have him : ξ.im = 0 := (Complex.nonneg_iff.mp hξ).2.symm
      exact Complex.ext rfl (by simp [him]))
    (fun a _ ξ hξ => by
      change (0 : ℂ) ≤ a (star (a (star ξ)))
      have him : ξ.im = 0 := (Complex.nonneg_iff.mp hξ).2.symm
      have hξs : star ξ = ξ := Complex.ext rfl (by simp [him])
      have ha1 : a ξ = a 1 * ξ := by
        have := a.map_smul ξ 1
        simpa [smul_eq_mul, mul_comm] using this
      have ha2 : a (star (a 1 * ξ)) = a 1 * (star (a 1) * star ξ) := by
        rw [star_mul]
        have := a.map_smul (star ξ * star (a 1)) 1
        simpa [smul_eq_mul, mul_comm, mul_assoc, mul_left_comm] using this
      rw [hξs, ha1, ha2, hξs, ← mul_assoc]
      exact mul_nonneg (mul_star_self_nonneg (a 1)) hξ)
    (fun η => by
      refine ⟨fun hη ξ hξ => ?_, fun h => ?_⟩
      · dsimp
        change (0 : ℂ) ≤ η * star ξ
        have him : ξ.im = 0 := (Complex.nonneg_iff.mp hξ).2.symm
        have hξs : star ξ = ξ := Complex.ext rfl (by simp [him])
        rw [hξs]
        exact mul_nonneg hη (show (0 : ℂ) ≤ ξ from hξ)
      · have h1 := h 1 (by change (0 : ℂ) ≤ 1; exact zero_le_one)
        simpa using h1)

/-- Comparison theorem relating the real `StandardFormCore.tomitaAtomSeed` (`ℝ`) on doubled
space to the complex Hilbert-space `HaagerupStandardForm` on `VonNeumannAlgebra H` (`ℂ`). -/
theorem standardFormCore_tomitaAtom_comparison
    {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀] :
    Nonempty (InfoGeometry.Canonical.StandardFormCore.StandardFormSeed H₀) ∧
      ∃ (M : VonNeumannAlgebra ℂ), Nonempty (HaagerupStandardForm M) :=
  ⟨⟨InfoGeometry.Canonical.StandardFormCore.tomitaAtomSeed (H := H₀)⟩,
    scalarVNa, ⟨scalarHaagerupStandardForm⟩⟩

end GenericStandardForm

section ComplexMatrixStandardForm

/-- Hilbert–Schmidt carrier space `EuclideanSpace ℂ (Fin n × Fin n)` for `M_n(ℂ)`. -/
@[reducible] def MatrixHS (n : ℕ) : Type 0 := EuclideanSpace ℂ (Fin n × Fin n)

/-- Matrix view of a Hilbert–Schmidt vector `v : MatrixHS n`. -/
def matOfHS {n : ℕ} (v : MatrixHS n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => v.ofLp (i, j)

/-- Hilbert–Schmidt vector view of a matrix `M : Matrix (Fin n) (Fin n) ℂ`. -/
def hsOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : MatrixHS n :=
  (WithLp.equiv 2 (Fin n × Fin n → ℂ)).symm (fun p => M p.1 p.2)

@[simp] theorem matOfHS_hsOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matOfHS (hsOfMat M) = M := rfl

@[simp] theorem hsOfMat_matOfHS {n : ℕ} (v : MatrixHS n) :
    hsOfMat (matOfHS v) = v := by
  refine PiLp.ext fun p => ?_
  rfl

@[simp] theorem hsOfMat_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    hsOfMat (A + B) = hsOfMat A + hsOfMat B := rfl

@[simp] theorem hsOfMat_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    hsOfMat (c • A) = c • hsOfMat A := rfl

theorem hsInner_eq_trace {n : ℕ} (u v : MatrixHS n) :
    ⟪u, v⟫_ℂ = ((matOfHS u).conjTranspose * matOfHS v).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  change v.ofLp (k, i) * star (u.ofLp (k, i)) =
    star (matOfHS u k i) * matOfHS v k i
  exact mul_comm _ _

private def matLeftLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : MatrixHS n →ₗ[ℂ] MatrixHS n where
  toFun v := hsOfMat (M * matOfHS v)
  map_add' u v := by
    refine PiLp.ext fun p => ?_
    change (M * (matOfHS u + matOfHS v)) p.1 p.2 = _
    rw [Matrix.mul_add]
    rfl
  map_smul' c v := by
    refine PiLp.ext fun p => ?_
    change (M * (c • matOfHS v)) p.1 p.2 = _
    rw [Matrix.mul_smul]
    rfl

/-- Bounded left matrix multiplication operator on `MatrixHS n`. -/
def matLeftCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : MatrixHS n →L[ℂ] MatrixHS n :=
  LinearMap.mkContinuous (matLeftLinear M) (‖(hsOfMat M)‖) (fun v => by
    change ‖hsOfMat (M * matOfHS v)‖ ≤ ‖hsOfMat M‖ * ‖v‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have lhs_sq : ‖hsOfMat (M * matOfHS v)‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ‖(M * matOfHS v) i j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rw [Fintype.sum_prod_type]
      rfl
    have rhs_sq : (‖hsOfMat M‖ * ‖v‖) ^ 2 =
        (∑ i : Fin n, ∑ k : Fin n, ‖M i k‖ ^ 2) *
          (∑ k : Fin n, ∑ j : Fin n, ‖matOfHS v k j‖ ^ 2) := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rfl
    rw [lhs_sq, rhs_sq]
    have hrow : ∀ i j : Fin n,
        ‖(M * matOfHS v) i j‖ ^ 2 ≤
          (∑ k : Fin n, ‖M i k‖ ^ 2) * (∑ k : Fin n, ‖matOfHS v k j‖ ^ 2) := by
      intro i j
      calc
        ‖(M * matOfHS v) i j‖ ^ 2
            = ‖∑ k : Fin n, M i k * matOfHS v k j‖ ^ 2 := by simp [Matrix.mul_apply]
        _ ≤ (∑ k : Fin n, ‖M i k‖ * ‖matOfHS v k j‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
        _ ≤ (∑ k : Fin n, ‖M i k‖ ^ 2) * (∑ k : Fin n, ‖matOfHS v k j‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖M i k‖)
                (fun k => ‖matOfHS v k j‖)
    calc
      ∑ i : Fin n, ∑ j : Fin n, ‖(M * matOfHS v) i j‖ ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (∑ k : Fin n, ‖M i k‖ ^ 2) * (∑ k : Fin n, ‖matOfHS v k j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrow i j
      _ = ∑ i : Fin n, (∑ k : Fin n, ‖M i k‖ ^ 2) * ∑ j : Fin n, ∑ k : Fin n, ‖matOfHS v k j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      _ = (∑ i : Fin n, ∑ k : Fin n, ‖M i k‖ ^ 2) * ∑ j : Fin n, ∑ k : Fin n, ‖matOfHS v k j‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin n, ∑ k : Fin n, ‖M i k‖ ^ 2) * ∑ k : Fin n, ∑ j : Fin n, ‖matOfHS v k j‖ ^ 2 := by
            congr 1
            exact Finset.sum_comm)

private def matRightLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : MatrixHS n →ₗ[ℂ] MatrixHS n where
  toFun v := hsOfMat (matOfHS v * M)
  map_add' u v := by
    refine PiLp.ext fun p => ?_
    change ((matOfHS u + matOfHS v) * M) p.1 p.2 = _
    rw [Matrix.add_mul]
    rfl
  map_smul' c v := by
    refine PiLp.ext fun p => ?_
    change ((c • matOfHS v) * M) p.1 p.2 = _
    rw [Matrix.smul_mul]
    rfl

/-- Bounded right matrix multiplication operator `v ↦ v * M` on `MatrixHS n`. -/
def matRightCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) : MatrixHS n →L[ℂ] MatrixHS n :=
  LinearMap.mkContinuous (matRightLinear M) (‖(hsOfMat M)‖) (fun v => by
    change ‖hsOfMat (matOfHS v * M)‖ ≤ ‖hsOfMat M‖ * ‖v‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have lhs_sq : ‖hsOfMat (matOfHS v * M)‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, ‖(matOfHS v * M) i j‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      rfl
    have rhs_sq : (‖hsOfMat M‖ * ‖v‖) ^ 2 =
        (∑ k : Fin n, ∑ j : Fin n, ‖M k j‖ ^ 2) *
          (∑ i : Fin n, ∑ k : Fin n, ‖matOfHS v i k‖ ^ 2) := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      rfl
    rw [lhs_sq, rhs_sq]
    have hcol : ∀ i j : Fin n,
        ‖(matOfHS v * M) i j‖ ^ 2 ≤
          (∑ k : Fin n, ‖matOfHS v i k‖ ^ 2) * (∑ k : Fin n, ‖M k j‖ ^ 2) := by
      intro i j
      calc
        ‖(matOfHS v * M) i j‖ ^ 2
            = ‖∑ k : Fin n, matOfHS v i k * M k j‖ ^ 2 := by simp [Matrix.mul_apply]
        _ ≤ (∑ k : Fin n, ‖matOfHS v i k‖ * ‖M k j‖) ^ 2 := by
              gcongr
              exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => norm_mul _ _)
        _ ≤ (∑ k : Fin n, ‖matOfHS v i k‖ ^ 2) * (∑ k : Fin n, ‖M k j‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖matOfHS v i k‖)
                (fun k => ‖M k j‖)
    calc
      ∑ i : Fin n, ∑ j : Fin n, ‖(matOfHS v * M) i j‖ ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (∑ k : Fin n, ‖matOfHS v i k‖ ^ 2) * (∑ k : Fin n, ‖M k j‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcol i j
      _ = ∑ i : Fin n, (∑ k : Fin n, ‖matOfHS v i k‖ ^ 2) * ∑ j : Fin n, ∑ k : Fin n, ‖M k j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum]
      _ = (∑ i : Fin n, ∑ k : Fin n, ‖matOfHS v i k‖ ^ 2) * ∑ j : Fin n, ∑ k : Fin n, ‖M k j‖ ^ 2 :=
            (Finset.sum_mul _ _ _).symm
      _ = (∑ k : Fin n, ∑ j : Fin n, ‖M k j‖ ^ 2) * ∑ i : Fin n, ∑ k : Fin n, ‖matOfHS v i k‖ ^ 2 := by
            rw [mul_comm, Finset.sum_comm])

@[simp] theorem matLeftCLM_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (v : MatrixHS n) :
    matLeftCLM n M v = hsOfMat (M * matOfHS v) := rfl

@[simp] theorem matRightCLM_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (v : MatrixHS n) :
    matRightCLM n M v = hsOfMat (matOfHS v * M) := rfl

theorem matLeftCLM_star (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    star (matLeftCLM n M) = matLeftCLM n M.conjTranspose := by
  refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    hsInner_eq_trace, hsInner_eq_trace]
  change ((matOfHS (hsOfMat (M * matOfHS v))).conjTranspose * matOfHS u).trace =
    ((matOfHS v).conjTranspose * matOfHS (hsOfMat (M.conjTranspose * matOfHS u))).trace
  rw [matOfHS_hsOfMat, matOfHS_hsOfMat, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem matLeftCLM_comm_matRightCLM (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℂ) :
    Commute (matLeftCLM n M) (matRightCLM n N) := by
  refine ContinuousLinearMap.ext fun v => ?_
  change hsOfMat (M * (matOfHS v * N)) = hsOfMat ((M * matOfHS v) * N)
  rw [Matrix.mul_assoc]

/-- Left regular `VonNeumannAlgebra (MatrixHS n)` of `n × n` complex matrices acting on
Hilbert–Schmidt space `EuclideanSpace ℂ (Fin n × Fin n)`. -/
def matLeftVNa (n : ℕ) : VonNeumannAlgebra (MatrixHS n) where
  carrier := Set.range (matLeftCLM n)
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨A * B, ContinuousLinearMap.ext fun v => ?_⟩
    change hsOfMat ((A * B) * matOfHS v) = hsOfMat (A * (B * matOfHS v))
    rw [Matrix.mul_assoc]
  one_mem' := ⟨1, ContinuousLinearMap.ext fun v => by
    change hsOfMat (1 * matOfHS v) = v
    rw [Matrix.one_mul, hsOfMat_matOfHS]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨A + B, ContinuousLinearMap.ext fun v => ?_⟩
    change hsOfMat ((A + B) * matOfHS v) = hsOfMat (A * matOfHS v) + hsOfMat (B * matOfHS v)
    rw [Matrix.add_mul, hsOfMat_add]
  zero_mem' := ⟨0, ContinuousLinearMap.ext fun v => by
    change hsOfMat (0 * matOfHS v) = 0
    rw [Matrix.zero_mul]
    rfl⟩
  algebraMap_mem' c := ⟨c • 1, ContinuousLinearMap.ext fun v => by
    change hsOfMat ((c • 1) * matOfHS v) = c • v
    rw [Matrix.smul_mul, Matrix.one_mul, hsOfMat_smul, hsOfMat_matOfHS]⟩
  star_mem' := by
    rintro _ ⟨M, rfl⟩
    exact ⟨M.conjTranspose, (matLeftCLM_star n M).symm⟩
  centralizer_centralizer' := by
    refine le_antisymm (fun T hT => ?_) Set.subset_centralizer_centralizer
    have hRmem : ∀ N : Matrix (Fin n) (Fin n) ℂ,
        matRightCLM n N ∈ Set.centralizer (Set.range (matLeftCLM n)) := by
      rintro N _ ⟨M, rfl⟩
      exact (matLeftCLM_comm_matRightCLM n M N).eq
    refine ⟨matOfHS (T (hsOfMat 1)), ContinuousLinearMap.ext fun v => ?_⟩
    have hcomm := hT (matRightCLM n (matOfHS v)) (hRmem (matOfHS v))
    have hpt := congrArg (fun S : MatrixHS n →L[ℂ] MatrixHS n => S (hsOfMat 1)) hcomm
    have h1 : (matRightCLM n (matOfHS v)) (hsOfMat 1) = v := by
      rw [matRightCLM_apply, matOfHS_hsOfMat, Matrix.one_mul, hsOfMat_matOfHS]
    change hsOfMat (matOfHS (T (hsOfMat 1)) * matOfHS v) =
      T ((matRightCLM n (matOfHS v)) (hsOfMat 1)) at hpt
    rw [h1] at hpt
    rw [matLeftCLM_apply, ← hpt]

/-- Modular conjugation `J(X) = Xᴴ` on Hilbert–Schmidt space `MatrixHS n`. -/
def matHSJ (n : ℕ) : AntiUnitaryInvolution (MatrixHS n) :=
  AntiUnitaryInvolution.mk
    { toFun := fun v => hsOfMat (matOfHS v).conjTranspose
      map_add' := fun u v => by
        refine PiLp.ext fun p => ?_
        change (matOfHS (u + v)).conjTranspose p.1 p.2 = _
        have h : matOfHS (u + v) = matOfHS u + matOfHS v := rfl
        rw [h, Matrix.conjTranspose_add]
        rfl
      map_smul' := fun c v => by
        refine PiLp.ext fun p => ?_
        change (matOfHS (c • v)).conjTranspose p.1 p.2 = _
        have h : matOfHS (c • v) = c • matOfHS v := rfl
        rw [h, Matrix.conjTranspose_smul]
        rfl
      involutive' := fun v => by
        dsimp
        rw [Matrix.conjTranspose_conjTranspose, hsOfMat_matOfHS] }
    (fun u v => by
      rw [hsInner_eq_trace, hsInner_eq_trace]
      change ((matOfHS (hsOfMat (matOfHS u).conjTranspose)).conjTranspose *
          matOfHS (hsOfMat (matOfHS v).conjTranspose)).trace =
        ((matOfHS v).conjTranspose * matOfHS u).trace
      rw [matOfHS_hsOfMat, matOfHS_hsOfMat, Matrix.conjTranspose_conjTranspose]
      exact Matrix.trace_mul_comm (matOfHS u) (matOfHS v).conjTranspose)

theorem AdJCLM_matLeftCLM (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    AntiUnitaryInvolution.AdJCLM (matHSJ n) (matLeftCLM n M) = matRightCLM n M.conjTranspose := by
  refine ContinuousLinearMap.ext fun v => ?_
  change hsOfMat (M * (matOfHS v).conjTranspose).conjTranspose =
    hsOfMat (matOfHS v * M.conjTranspose)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private theorem mat_posSemidef_of_dotProduct_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ x : Fin n → ℂ, (0 : ℂ) ≤ star x ⬝ᵥ Matrix.mulVec M x) : M.PosSemidef := by
  have hstar : ∀ z : ℂ, (0 : ℂ) ≤ z → star z = z := fun z hz => by
    have him : z.im = 0 := (Complex.nonneg_iff.mp hz).2.symm
    exact Complex.ext rfl (by simp [him])
  have hquad : ∀ x : Fin n → ℂ,
      star x ⬝ᵥ Matrix.mulVec (M - M.conjTranspose) x = 0 := by
    intro x
    have hs := hstar _ (h x)
    have hconj : star (star x ⬝ᵥ Matrix.mulVec M x) =
        star x ⬝ᵥ Matrix.mulVec M.conjTranspose x := by
      simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Matrix.conjTranspose_apply,
        Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [star_star]
        ring
    have hsub : star x ⬝ᵥ Matrix.mulVec (M - M.conjTranspose) x =
        star x ⬝ᵥ Matrix.mulVec M x - star x ⬝ᵥ Matrix.mulVec M.conjTranspose x := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsub, ← hconj, hs, sub_self]
  let D := M - M.conjTranspose
  have hherm : M.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    have hii : D i i = 0 := by
      have h0 := hquad (Pi.single i 1)
      simpa [D, dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    have hjj : D j j = 0 := by
      have h0 := hquad (Pi.single j 1)
      simpa [D, dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    have hadd : D i j + D j i = 0 := by
      have h0 := hquad (Pi.single i 1 + Pi.single j 1)
      have hcalc : star (Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ
            Matrix.mulVec D (Pi.single i 1 + Pi.single j 1) =
          D i i + D i j + D j i + D j j := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply, Finset.sum_add_distrib, add_mul, mul_add]
        ring
      rw [hcalc, hii, hjj, zero_add, add_zero] at h0
      exact h0
    have hI : D i j - D j i = 0 := by
      have h0 := hquad (Pi.single i 1 + Complex.I • Pi.single j 1)
      have hsL : star (Pi.single i (1 : ℂ) + Complex.I • Pi.single j 1) =
          Pi.single i (1 : ℂ) + (-Complex.I) • Pi.single j 1 := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_add, star_mul',
          Pi.single_apply, Complex.star_def, Complex.conj_I]
        split_ifs <;> simp
      have h1 : ∀ (a : Fin n) (f : Fin n → ℂ),
          (∑ x : Fin n, (Pi.single a (1 : ℂ) : Fin n → ℂ) x * f x) = f a := by
        intro a f
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have h2 : ∀ (a : Fin n) (f : Fin n → ℂ),
          (∑ x : Fin n, f x * (Pi.single a (1 : ℂ) : Fin n → ℂ) x) = f a := by
        intro a f
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hmul : ∀ v : Fin n → ℂ,
          (Pi.single i (1 : ℂ) + (-Complex.I) • Pi.single j 1) ⬝ᵥ v = v i - Complex.I * v j := by
        intro v
        simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [h1 i v, h1 j v]
        ring
      have hv : ∀ k : Fin n,
          Matrix.mulVec D (Pi.single i (1 : ℂ) + Complex.I • Pi.single j 1) k =
            D k i + Complex.I * D k j := by
        intro k
        simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_left_comm _ Complex.I, ← Finset.mul_sum]
        rw [h2 i (D k), h2 j (D k)]
      have hcalc : star (Pi.single i (1 : ℂ) + Complex.I • Pi.single j 1) ⬝ᵥ
            Matrix.mulVec D (Pi.single i 1 + Complex.I • Pi.single j 1) =
          D i i + Complex.I * D i j - Complex.I * D j i + D j j := by
        rw [hsL, hmul, hv i, hv j]
        linear_combination -(D j j) * Complex.I_sq
      rw [hcalc, hii, hjj, zero_add, add_zero] at h0
      have h1 : Complex.I * (D i j - D j i) = 0 := by
        calc
          Complex.I * (D i j - D j i) = Complex.I * D i j - Complex.I * D j i := mul_sub _ _ _
          _ = 0 := h0
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    have hD : D i j = 0 := by
      have h2 : 2 * D i j = 0 := by
        calc
          2 * D i j = (D i j + D j i) + (D i j - D j i) := by ring
          _ = 0 := by rw [hadd, hI, add_zero]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact (sub_eq_zero.mp hD).symm
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  exact ⟨hherm, h⟩

/-- Unconditional Haagerup standard form `(matLeftVNa n, MatrixHS n, matHSJ n, PSD cone)` for
`M_n(ℂ)` for every `n : ℕ`. -/
def complexMatrixHaagerupStandardForm (n : ℕ) : HaagerupStandardForm (matLeftVNa n) :=
  HaagerupStandardForm.mk
    (matHSJ n)
    { v : MatrixHS n | (matOfHS v).PosSemidef }
    (by
      rintro _ ⟨M, rfl⟩
      rw [AdJCLM_matLeftCLM, VonNeumannAlgebra.mem_commutant_iff]
      rintro _ ⟨A, rfl⟩
      exact (matLeftCLM_comm_matRightCLM n A M.conjTranspose).eq)
    (by
      intro S hS
      rw [VonNeumannAlgebra.mem_commutant_iff] at hS
      refine ⟨(matOfHS (S (hsOfMat 1))).conjTranspose, ContinuousLinearMap.ext fun v => ?_⟩
      have hJ : AntiUnitaryInvolution.AdJCLM (matHSJ n) S v =
          hsOfMat (matOfHS (S (hsOfMat (matOfHS v).conjTranspose))).conjTranspose := rfl
      have hSw := congrArg (fun T : MatrixHS n →L[ℂ] MatrixHS n => T (hsOfMat 1))
        (hS (matLeftCLM n (matOfHS v).conjTranspose) ⟨(matOfHS v).conjTranspose, rfl⟩).symm
      change S (matLeftCLM n (matOfHS v).conjTranspose (hsOfMat 1)) =
        matLeftCLM n (matOfHS v).conjTranspose (S (hsOfMat 1)) at hSw
      rw [matLeftCLM_apply, matOfHS_hsOfMat, Matrix.mul_one, matLeftCLM_apply] at hSw
      rw [hJ, hSw, matOfHS_hsOfMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rfl)
    (by
      rintro z ⟨M, rfl⟩ hz
      rw [VonNeumannAlgebra.mem_commutant_iff] at hz
      rw [AdJCLM_matLeftCLM, matLeftCLM_star]
      refine ContinuousLinearMap.ext fun v => ?_
      have hMstar : matOfHS v * M.conjTranspose = M.conjTranspose * matOfHS v := by
        have hcomm2 := congrArg (fun T : MatrixHS n →L[ℂ] MatrixHS n => T (hsOfMat 1))
          (hz (matLeftCLM n (matOfHS v).conjTranspose) ⟨(matOfHS v).conjTranspose, rfl⟩)
        change matLeftCLM n (matOfHS v).conjTranspose (matLeftCLM n M (hsOfMat 1)) =
          matLeftCLM n M (matLeftCLM n (matOfHS v).conjTranspose (hsOfMat 1)) at hcomm2
        simp only [matLeftCLM_apply, matOfHS_hsOfMat, Matrix.mul_one] at hcomm2
        have hM2 := congrArg matOfHS hcomm2
        simp only [matOfHS_hsOfMat] at hM2
        have h2 := congrArg Matrix.conjTranspose hM2
        simpa [Matrix.conjTranspose_mul] using h2.symm
      change hsOfMat (matOfHS v * M.conjTranspose) = hsOfMat (M.conjTranspose * matOfHS v)
      rw [hMstar])
    (fun ξ hξ => by
      change hsOfMat (matOfHS ξ).conjTranspose = ξ
      rw [hξ.isHermitian.eq, hsOfMat_matOfHS])
    (by
      rintro _ ⟨M, rfl⟩ ξ hξ
      change (matOfHS (matLeftCLM n M (AntiUnitaryInvolution.AdJCLM (matHSJ n) (matLeftCLM n M) ξ))).PosSemidef
      rw [AdJCLM_matLeftCLM, matRightCLM_apply, matLeftCLM_apply, matOfHS_hsOfMat, matOfHS_hsOfMat,
        ← Matrix.mul_assoc]
      exact hξ.mul_mul_conjTranspose_same M)
    (fun η => by
      refine ⟨fun hη ξ hξ => ?_, fun h => ?_⟩
      · rw [hsInner_eq_trace, hξ.isHermitian.eq]
        classical
        have hspec := hξ.isHermitian.spectral_theorem
        let U : Matrix (Fin n) (Fin n) ℂ := hξ.isHermitian.eigenvectorUnitary
        let D : Matrix (Fin n) (Fin n) ℂ :=
          Matrix.diagonal (RCLike.ofReal ∘ hξ.isHermitian.eigenvalues)
        have htrace : (matOfHS ξ * matOfHS η).trace =
            (D * (U.conjTranspose * matOfHS η * U)).trace := by
          conv_lhs => rw [hspec]
          change (U * D * U.conjTranspose * matOfHS η).trace =
            (D * (U.conjTranspose * matOfHS η * U)).trace
          rw [Matrix.mul_assoc U D U.conjTranspose, Matrix.mul_assoc U (D * U.conjTranspose) (matOfHS η),
            Matrix.trace_mul_comm U ((D * U.conjTranspose) * matOfHS η),
            Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc U.conjTranspose (matOfHS η) U]
        rw [htrace]
        have hsum : (D * (U.conjTranspose * matOfHS η * U)).trace =
            ∑ i : Fin n, ((hξ.isHermitian.eigenvalues i : ℂ) *
              (U.conjTranspose * matOfHS η * U) i i) := by
          simp [D, Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
        rw [hsum]
        refine Finset.sum_nonneg fun i _ => mul_nonneg
          (by exact_mod_cast hξ.eigenvalues_nonneg i) ?_
        have hcol : (U.conjTranspose * matOfHS η * U) i i =
            star (fun k => U k i) ⬝ᵥ Matrix.mulVec (matOfHS η) (fun k => U k i) := by
          simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
            Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]
          rw [Finset.sum_comm]
        rw [hcol]
        exact hη.dotProduct_mulVec_nonneg (fun k => U k i)
      · refine mat_posSemidef_of_dotProduct_nonneg fun x => ?_
        let P_x : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => x i * star (x j)
        have hPx_herm : P_x.IsHermitian := by
          ext i j
          simp [P_x, mul_comm]
        have hPx_psd : P_x.PosSemidef := by
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨hPx_herm, fun y => ?_⟩
          have hfac : star y ⬝ᵥ Matrix.mulVec P_x y =
              star (star y ⬝ᵥ x) * (star y ⬝ᵥ x) := by
            calc
              star y ⬝ᵥ Matrix.mulVec P_x y
                  = ∑ i : Fin n, (star (y i) * x i) * ∑ j : Fin n, star (x j) * y j := by
                      simp only [dotProduct, Matrix.mulVec, P_x, Matrix.of_apply, Pi.star_apply,
                        Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                        ring
              _ = (∑ i : Fin n, star (y i) * x i) * (∑ j : Fin n, star (x j) * y j) :=
                    (Finset.sum_mul _ _ _).symm
              _ = (∑ j : Fin n, star (x j) * y j) * (∑ i : Fin n, star (y i) * x i) := mul_comm _ _
              _ = star (star y ⬝ᵥ x) * (star y ⬝ᵥ x) := by
                    simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star, mul_comm]
          rw [hfac]
          exact star_mul_self_nonneg _
        have h0 := h (hsOfMat P_x) (by simpa [matOfHS_hsOfMat] using hPx_psd)
        rw [hsInner_eq_trace, matOfHS_hsOfMat] at h0
        have htr : (P_x.conjTranspose * matOfHS η).trace = star x ⬝ᵥ Matrix.mulVec (matOfHS η) x := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            P_x, Matrix.of_apply, star_mul', star_star, dotProduct, Matrix.mulVec,
            Pi.star_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rwa [htr] at h0)

/-- Bridge connecting `matHSJ`, `matLeftCLM`, and `matRightCLM` on `MatrixHS n` with
`InfoGeometry.Modular.ComplexMatrixTomitaDuality.matrixJ`, `leftMul`, and `rightMul`. -/
theorem complexMatrixHaagerupStandardForm_bridge (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (v : MatrixHS n) :
    matOfHS (matHSJ n v) = InfoGeometry.Modular.ComplexMatrixTomitaDuality.matrixJ n (matOfHS v) ∧
      matOfHS (matLeftCLM n M v) = InfoGeometry.Modular.ComplexMatrixTomitaDuality.leftMul n M (matOfHS v) ∧
      matOfHS (matRightCLM n M v) = InfoGeometry.Modular.ComplexMatrixTomitaDuality.rightMul n M (matOfHS v) :=
  ⟨by ext i j; rfl, by ext i j; rfl, by ext i j; rfl⟩

private def matHS_mulMap (n : ℕ) : (MatrixHS n ⊗[ℂ] MatrixHS n) →ₗ[ℂ] MatrixHS n :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun X Y : MatrixHS n => hsOfMat (matOfHS X * matOfHS Y))
      (fun X₁ X₂ Y => by
        refine PiLp.ext fun p => ?_
        change ((matOfHS X₁ + matOfHS X₂) * matOfHS Y) p.1 p.2 = _
        rw [Matrix.add_mul]; rfl)
      (fun c X Y => by
        refine PiLp.ext fun p => ?_
        change ((c • matOfHS X) * matOfHS Y) p.1 p.2 = _
        rw [Matrix.smul_mul]; rfl)
      (fun X Y₁ Y₂ => by
        refine PiLp.ext fun p => ?_
        change (matOfHS X * (matOfHS Y₁ + matOfHS Y₂)) p.1 p.2 = _
        rw [Matrix.mul_add]; rfl)
      (fun c X Y => by
        refine PiLp.ext fun p => ?_
        change (matOfHS X * (c • matOfHS Y)) p.1 p.2 = _
        rw [Matrix.mul_smul]; rfl))

private def matHS_sesq (n : ℕ) :
    (MatrixHS n ⊗[ℂ] MatrixHS n) →ₗ⋆[ℂ] ((MatrixHS n ⊗[ℂ] MatrixHS n) →ₗ[ℂ] ℂ) where
  toFun u :=
    { toFun := fun v => ⟪matHS_mulMap n u, matHS_mulMap n v⟫_ℂ
      map_add' := fun v₁ v₂ => by rw [map_add, inner_add_right]
      map_smul' := fun c v => by rw [map_smul, inner_smul_right]; rfl }
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    change ⟪matHS_mulMap n (u₁ + u₂), matHS_mulMap n v⟫_ℂ =
      ⟪matHS_mulMap n u₁, matHS_mulMap n v⟫_ℂ + ⟪matHS_mulMap n u₂, matHS_mulMap n v⟫_ℂ
    rw [map_add, inner_add_left]
  map_smul' c u := LinearMap.ext fun v => by
    change ⟪matHS_mulMap n (c • u), matHS_mulMap n v⟫_ℂ =
      starRingEnd ℂ c • ⟪matHS_mulMap n u, matHS_mulMap n v⟫_ℂ
    rw [map_smul, inner_smul_left]
    rfl

private theorem matHS_mulMap_left (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (w : MatrixHS n ⊗[ℂ] MatrixHS n) :
    matHS_mulMap n (TensorProduct.map (matLeftCLM n A).toLinearMap LinearMap.id w) =
      matLeftCLM n A (matHS_mulMap n w) := by
  refine TensorProduct.inductionOn w ?_ ?_
  · intro x y
    rw [TensorProduct.map_tmul]
    change hsOfMat ((A * matOfHS x) * matOfHS y) = hsOfMat (A * (matOfHS x * matOfHS y))
    rw [Matrix.mul_assoc]
  · intro p q hp hq
    simp only [map_add, hp, hq]

private theorem matHS_mulMap_right (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ)
    (w : MatrixHS n ⊗[ℂ] MatrixHS n) :
    matHS_mulMap n (TensorProduct.map LinearMap.id (matRightCLM n B).toLinearMap w) =
      matRightCLM n B (matHS_mulMap n w) := by
  refine TensorProduct.inductionOn w ?_ ?_
  · intro x y
    rw [TensorProduct.map_tmul]
    change hsOfMat (matOfHS x * (matOfHS y * B)) = hsOfMat ((matOfHS x * matOfHS y) * B)
    rw [Matrix.mul_assoc]
  · intro p q hp hq
    simp only [map_add, hp, hq]

private theorem matRightCLM_star (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) :
    star (matRightCLM n B) = matRightCLM n B.conjTranspose := by
  refine ContinuousLinearMap.ext fun z => ext_inner_left ℂ fun z' => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    hsInner_eq_trace, hsInner_eq_trace]
  change ((matOfHS z' * B).conjTranspose * matOfHS z).trace =
    ((matOfHS z').conjTranspose * (matOfHS z * B.conjTranspose)).trace
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc B.conjTranspose,
    Matrix.trace_mul_comm B.conjTranspose, Matrix.mul_assoc]

private theorem matHS_sesq_left_adj (n : ℕ)
    (T : MatrixHS n →L[ℂ] MatrixHS n) (A : Matrix (Fin n) (Fin n) ℂ) (hT : T = matLeftCLM n A)
    (T' : MatrixHS n →L[ℂ] MatrixHS n) (hT' : T' = matLeftCLM n A.conjTranspose)
    (u v : MatrixHS n ⊗[ℂ] MatrixHS n) :
    matHS_sesq n (TensorProduct.map T.toLinearMap LinearMap.id u) v =
      matHS_sesq n u (TensorProduct.map T'.toLinearMap LinearMap.id v) := by
  subst hT
  subst hT'
  change ⟪matHS_mulMap n (TensorProduct.map (matLeftCLM n A).toLinearMap LinearMap.id u),
      matHS_mulMap n v⟫_ℂ =
    ⟪matHS_mulMap n u,
      matHS_mulMap n (TensorProduct.map (matLeftCLM n A.conjTranspose).toLinearMap LinearMap.id v)⟫_ℂ
  rw [matHS_mulMap_left, matHS_mulMap_left, ← matLeftCLM_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem matHS_sesq_left_norm_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (u : MatrixHS n ⊗[ℂ] MatrixHS n) :
    Complex.re (matHS_sesq n
        (TensorProduct.map (matLeftCLM n A).toLinearMap LinearMap.id u)
        (TensorProduct.map (matLeftCLM n A).toLinearMap LinearMap.id u)) ≤
      ‖matLeftCLM n A‖ ^ 2 * Complex.re (matHS_sesq n u u) := by
  change Complex.re ⟪matHS_mulMap n (TensorProduct.map (matLeftCLM n A).toLinearMap LinearMap.id u),
      matHS_mulMap n (TensorProduct.map (matLeftCLM n A).toLinearMap LinearMap.id u)⟫_ℂ ≤
    ‖matLeftCLM n A‖ ^ 2 * Complex.re ⟪matHS_mulMap n u, matHS_mulMap n u⟫_ℂ
  rw [matHS_mulMap_left]
  have h1 : Complex.re ⟪matLeftCLM n A (matHS_mulMap n u), matLeftCLM n A (matHS_mulMap n u)⟫_ℂ =
      ‖matLeftCLM n A (matHS_mulMap n u)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (matLeftCLM n A (matHS_mulMap n u))
  have h2 : Complex.re ⟪matHS_mulMap n u, matHS_mulMap n u⟫_ℂ = ‖matHS_mulMap n u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (matHS_mulMap n u)
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((matLeftCLM n A).le_opNorm (matHS_mulMap n u)) 2

private theorem matHS_sesq_right_adj (n : ℕ)
    (R : MatrixHS n →L[ℂ] MatrixHS n) (B : Matrix (Fin n) (Fin n) ℂ) (hR : R = matRightCLM n B)
    (R' : MatrixHS n →L[ℂ] MatrixHS n) (hR' : R' = matRightCLM n B.conjTranspose)
    (u v : MatrixHS n ⊗[ℂ] MatrixHS n) :
    matHS_sesq n (TensorProduct.map LinearMap.id R.toLinearMap u) v =
      matHS_sesq n u (TensorProduct.map LinearMap.id R'.toLinearMap v) := by
  subst hR
  subst hR'
  change ⟪matHS_mulMap n (TensorProduct.map LinearMap.id (matRightCLM n B).toLinearMap u),
      matHS_mulMap n v⟫_ℂ =
    ⟪matHS_mulMap n u,
      matHS_mulMap n (TensorProduct.map LinearMap.id (matRightCLM n B.conjTranspose).toLinearMap v)⟫_ℂ
  rw [matHS_mulMap_right, matHS_mulMap_right, ← matRightCLM_star,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private theorem matHS_sesq_right_norm_bound (n : ℕ)
    (R : MatrixHS n →L[ℂ] MatrixHS n) (B : Matrix (Fin n) (Fin n) ℂ) (hR : R = matRightCLM n B)
    (u : MatrixHS n ⊗[ℂ] MatrixHS n) :
    Complex.re (matHS_sesq n
        (TensorProduct.map LinearMap.id R.toLinearMap u)
        (TensorProduct.map LinearMap.id R.toLinearMap u)) ≤
      ‖R‖ ^ 2 * Complex.re (matHS_sesq n u u) := by
  subst hR
  change Complex.re ⟪matHS_mulMap n (TensorProduct.map LinearMap.id (matRightCLM n B).toLinearMap u),
      matHS_mulMap n (TensorProduct.map LinearMap.id (matRightCLM n B).toLinearMap u)⟫_ℂ ≤
    ‖matRightCLM n B‖ ^ 2 * Complex.re ⟪matHS_mulMap n u, matHS_mulMap n u⟫_ℂ
  rw [matHS_mulMap_right]
  have h1 : Complex.re ⟪matRightCLM n B (matHS_mulMap n u), matRightCLM n B (matHS_mulMap n u)⟫_ℂ =
      ‖matRightCLM n B (matHS_mulMap n u)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (matRightCLM n B (matHS_mulMap n u))
  have h2 : Complex.re ⟪matHS_mulMap n u, matHS_mulMap n u⟫_ℂ = ‖matHS_mulMap n u‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (matHS_mulMap n u)
  rw [h1, h2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((matRightCLM n B).le_opNorm (matHS_mulMap n u)) 2

private theorem matHS_rightRep_eq (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) :
    standardForm_rightRep (complexMatrixHaagerupStandardForm n)
        (MulOpposite.op ⟨matLeftCLM n B, B, rfl⟩) =
      matRightCLM n B :=
  ContinuousLinearMap.ext fun x => by
    change AntiUnitaryInvolution.AdJCLM (matHSJ n) (star (matLeftCLM n B)) x = _
    rw [matLeftCLM_star, AdJCLM_matLeftCLM, Matrix.conjTranspose_conjTranspose]

private theorem matHS_rightRep_star_eq (n : ℕ) (B : Matrix (Fin n) (Fin n) ℂ) :
    standardForm_rightRep (complexMatrixHaagerupStandardForm n)
        (MulOpposite.op (star ⟨matLeftCLM n B, B, rfl⟩)) =
      matRightCLM n B.conjTranspose :=
  ContinuousLinearMap.ext fun x => by
    change AntiUnitaryInvolution.AdJCLM (matHSJ n) (star (star (matLeftCLM n B))) x = _
    rw [star_star, AdJCLM_matLeftCLM]

private def matLeftVNa_connesFusion (n : ℕ) (sf : HaagerupStandardForm (matLeftVNa n))
    (hsf : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      standardForm_rightRep sf (MulOpposite.op ⟨matLeftCLM n B, B, rfl⟩) = matRightCLM n B)
    (hsf_star : ∀ B : Matrix (Fin n) (Fin n) ℂ,
      standardForm_rightRep sf (MulOpposite.op (star ⟨matLeftCLM n B, B, rfl⟩)) =
        matRightCLM n B.conjTranspose) :
    ConnesFusionPackage
      (standardForm_identityCorrespondence sf)
      (standardForm_identityCorrespondence sf) :=
  ConnesFusionPackage.mk
    (matHS_sesq n)
    (fun u v => inner_conj_symm (𝕜 := ℂ) (matHS_mulMap n u) (matHS_mulMap n v))
    (fun u => inner_self_nonneg (𝕜 := ℂ) (x := matHS_mulMap n u))
    (fun X b Y v => by
      rcases b with ⟨_, A, rfl⟩
      have hbal : matHS_mulMap n
            ((standardForm_identityCorrespondence sf).rAct X ⟨matLeftCLM n A, A, rfl⟩ ⊗ₜ[ℂ] Y) =
          matHS_mulMap n
            (X ⊗ₜ[ℂ] (standardForm_identityCorrespondence sf).lAct ⟨matLeftCLM n A, A, rfl⟩ Y) := by
        have hR : (standardForm_identityCorrespondence sf).rAct X ⟨matLeftCLM n A, A, rfl⟩ =
            matRightCLM n A X :=
          congrArg (fun T : MatrixHS n →L[ℂ] MatrixHS n => T X) (hsf A)
        have hL : (standardForm_identityCorrespondence sf).lAct ⟨matLeftCLM n A, A, rfl⟩ Y =
            matLeftCLM n A Y := rfl
        rw [hR, hL]
        change hsOfMat ((matOfHS X * A) * matOfHS Y) = hsOfMat (matOfHS X * (A * matOfHS Y))
        rw [Matrix.mul_assoc]
      exact congrArg (fun z => ⟪z, matHS_mulMap n v⟫_ℂ) hbal)
    (fun a u v => by
      rcases a with ⟨_, A, rfl⟩
      exact matHS_sesq_left_adj n _ A rfl _
        (by rw [map_star]; exact matLeftCLM_star n A) u v)
    (fun a u => by
      rcases a with ⟨_, A, rfl⟩
      exact matHS_sesq_left_norm_bound n A u)
    (fun b u v => by
      rcases b with ⟨_, B, rfl⟩
      exact matHS_sesq_right_adj n _ B (hsf B) _ (hsf_star B) u v)
    (fun b u => by
      rcases b with ⟨_, B, rfl⟩
      exact matHS_sesq_right_norm_bound n _ B (hsf B) u)

/-- Unconditional concrete `ConnesFusionPackage` on the standard-form identity correspondence of
`M_n(ℂ)` (`matLeftVNa n`), defined via Hilbert–Schmidt matrix multiplication `μ(X ⊗ Y) = X * Y`. -/
def complexMatrixConnesFusionPackage (n : ℕ) :
    ConnesFusionPackage
      (standardForm_identityCorrespondence (complexMatrixHaagerupStandardForm n))
      (standardForm_identityCorrespondence (complexMatrixHaagerupStandardForm n)) :=
  matLeftVNa_connesFusion n (complexMatrixHaagerupStandardForm n)
    (matHS_rightRep_eq n) (matHS_rightRep_star_eq n)

/-- Public bridge exposing the Hilbert–Schmidt sesquilinear pairing of
`complexMatrixConnesFusionPackage n` for any linear multiplication map sending
`x ⊗ₜ[ℂ] y` to `hsOfMat (matOfHS x * matOfHS y)`. -/
theorem complexMatrixConnesFusionPackage_sesq_eq (n : ℕ)
    (lMap : (MatrixHS n ⊗[ℂ] MatrixHS n) →ₗ[ℂ] MatrixHS n)
    (hlMap : ∀ x y : MatrixHS n, lMap (x ⊗ₜ[ℂ] y) = hsOfMat (matOfHS x * matOfHS y))
    (u v : MatrixHS n ⊗[ℂ] MatrixHS n) :
    (complexMatrixConnesFusionPackage n).sesq u v = ⟪lMap u, lMap v⟫_ℂ := by
  have hEq : ∀ w : MatrixHS n ⊗[ℂ] MatrixHS n, lMap w = matHS_mulMap n w := by
    intro w
    refine TensorProduct.inductionOn w (fun x y => ?_) (fun p q hp hq => ?_)
    · exact hlMap x y
    · simp only [map_add, hp, hq]
  change ⟪matHS_mulMap n u, matHS_mulMap n v⟫_ℂ = ⟪lMap u, lMap v⟫_ℂ
  rw [hEq u, hEq v]

end ComplexMatrixStandardForm

end StandardFormRoute

/-! =========================================================================
    8. Constructive Non-Empty Witnesses (T17 Compliance)
    ========================================================================= -/

section T17Witnesses

def t17_starAlgCorrespondenceWitness : StarAlgCorrespondence ℂ ℂ :=
  HilbertCorrespondence.toStarAlgCorrespondence nonInvertibleFaithfulCorr

def t17_starAlgCorrespondenceHomWitness :
    StarAlgCorrespondenceHom (matColCorr 1) (matColCorr 1) :=
  StarAlgCorrespondenceHom.id (matColCorr 1)

def t17_starAlgCorrespondenceEquivWitness :
    StarAlgCorrespondenceEquiv (matColCorr 1) (matColCorr 1) :=
  StarAlgCorrespondenceEquiv.refl (matColCorr 1)

def t17_hilbertCorrespondenceWitness : HilbertCorrespondence ℂ ℂ :=
  nonInvertibleFaithfulCorr

def t17_hilbertCorrespondenceHomWitness :
    HilbertCorrespondenceHom nonInvertibleFaithfulCorr nonInvertibleFaithfulCorr :=
  HilbertCorrespondenceHom.mk
    (ContinuousLinearMap.id ℂ _)
    (fun _ _ => rfl)
    (fun _ _ => rfl)

def t17_hilbertCorrespondenceUnitaryWitness :
    HilbertCorrespondenceUnitary nonInvertibleFaithfulCorr nonInvertibleFaithfulCorr :=
  HilbertCorrespondenceUnitary.refl nonInvertibleFaithfulCorr

def t17_vnaCorrespondenceWitness :
    VNaCorrespondence scalarVNa scalarVNa :=
  standardForm_vnaCorrespondence scalarHaagerupStandardForm

def t17_starAlgObjWitness : StarAlgObj :=
  StarAlgObj.mk ℂ

def t17_connesFusionPackageWitness :
    ConnesFusionPackage
      (standardForm_identityCorrespondence (complexMatrixHaagerupStandardForm 1))
      (standardForm_identityCorrespondence (complexMatrixHaagerupStandardForm 1)) :=
  complexMatrixConnesFusionPackage 1

def t17_connesFusionPreWitness :
    ConnesFusionPre (complexMatrixConnesFusionPackage 1) :=
  ConnesFusionPre.mk 0

def t17_uLiftCarrierWitness : ULiftCarrier ℂ :=
  ULiftCarrier.mk 0

def t17_correspondenceMoritaEquivalenceWitness :
    CorrespondenceMoritaEquivalence (Matrix (Fin 1) (Fin 1) ℂ) ℂ :=
  matrixMoritaCorrespondence 1

def t17_antiUnitaryInvolutionWitness : AntiUnitaryInvolution ℂ :=
  scalarHaagerupStandardForm.J

def t17_haagerupStandardFormWitness :
    HaagerupStandardForm scalarVNa :=
  scalarHaagerupStandardForm

end T17Witnesses

end InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
