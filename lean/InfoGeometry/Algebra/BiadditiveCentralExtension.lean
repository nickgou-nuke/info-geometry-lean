/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Algebra.Group.MinimalAxioms

set_option autoImplicit false

/-!
# Central extensions from biadditive cocycles

A biadditive map `C : M →+ M →+ R` defines a central group extension on
`M × R`. This construction needs no division by two. Its group commutator is
the antisymmetrization `C x y - C y x`; the familiar Heisenberg group is the
special case where that difference is the desired alternating form.
-/

universe u v

namespace InfoGeometry.Algebra.BiadditiveCentralExtension

variable {M : Type u} {R : Type v}
variable [AddCommGroup M] [AddCommGroup R]

/-- A carrier element consisting of a base coordinate and a central coordinate. -/
@[ext] structure Element (_C : M →+ M →+ R) : Type (max u v) where
  /-- Base coordinate of a central extension element. -/
  base : M
  /-- Central coordinate of a central extension element. -/
  center : R

namespace Element

variable (C : M →+ M →+ R)

/-- Constructive inhabited witness on `(0, 0)`. -/
instance : Inhabited (Element C) := ⟨⟨0, 0⟩⟩

/-- The central extension multiplication associated to `C`. -/
def mul (a b : Element C) : Element C :=
  ⟨a.base + b.base, a.center + b.center + C a.base b.base⟩

instance : Mul (Element C) := ⟨mul C⟩
instance : One (Element C) := ⟨⟨0, 0⟩⟩

/-- The inverse includes the diagonal cocycle correction, so no condition
`C x x = 0` is required. -/
def inv (a : Element C) : Element C :=
  ⟨-a.base, -a.center + C a.base a.base⟩

instance : Inv (Element C) := ⟨inv C⟩

@[simp] theorem base_mul (a b : Element C) : (a * b).base = a.base + b.base := rfl
@[simp] theorem center_mul (a b : Element C) :
    (a * b).center = a.center + b.center + C a.base b.base := rfl
@[simp] theorem base_mk (m : M) (r : R) : (⟨m, r⟩ : Element C).base = m := rfl
@[simp] theorem center_mk (m : M) (r : R) : (⟨m, r⟩ : Element C).center = r := rfl

@[simp] theorem base_one : (1 : Element C).base = 0 := rfl
@[simp] theorem center_one : (1 : Element C).center = 0 := rfl
@[simp] theorem base_inv (a : Element C) : a⁻¹.base = -a.base := rfl
@[simp] theorem center_inv (a : Element C) :
    a⁻¹.center = -a.center + C a.base a.base := rfl

theorem mul_assoc (a b d : Element C) : (a * b) * d = a * (b * d) := by
  apply Element.ext
  · simp [add_assoc]
  · simp only [center_mul, base_mul, AddMonoidHom.map_add, AddMonoidHom.add_apply]
    abel

theorem one_mul (a : Element C) : 1 * a = a := by
  apply Element.ext
  · simp
  · simp

theorem inv_mul (a : Element C) : a⁻¹ * a = 1 := by
  apply Element.ext
  · simp
  · simp [AddMonoidHom.map_neg, AddMonoidHom.neg_apply, add_assoc]

noncomputable instance : Group (Element C) :=
  Group.ofLeftAxioms (fun a b d => mul_assoc C a b d) (one_mul C) (inv_mul C)

theorem mul_one (a : Element C) : a * 1 = a := by
  apply Element.ext
  · simp
  · simp

theorem one_mul_right (a : Element C) : a * 1 = a := mul_one C a

theorem mul_inv (a : Element C) : a * a⁻¹ = 1 := by
  apply Element.ext
  · simp
  · simp

/-- The commutator is the antisymmetric part of the bilinear cocycle. -/
theorem commutator_eq (a b : Element C) :
    a * b * a⁻¹ * b⁻¹ = ⟨0, C a.base b.base - C b.base a.base⟩ := by
  apply Element.ext
  · simp [add_assoc]
  · simp only [center_mul, base_mul, base_inv, center_inv,
      AddMonoidHom.map_add, AddMonoidHom.add_apply,
      AddMonoidHom.map_neg, AddMonoidHom.neg_apply]
    abel

@[simp] theorem commutator_base (a b : Element C) :
    (a * b * a⁻¹ * b⁻¹).base = 0 := by
  simp [add_assoc]

/-- The scalar-coordinate formula for the group commutator. -/
theorem commutator_center (a b : Element C) :
    (a * b * a⁻¹ * b⁻¹).center = C a.base b.base - C b.base a.base := by
  rw [commutator_eq C a b]

/-- Purely central elements commute with every extension element. -/
theorem central_element_commutes (r : R) (a : Element C) :
    (⟨0, r⟩ : Element C) * a = a * ⟨0, r⟩ := by
  apply Element.ext
  · simp [add_comm]
  · simp [add_comm]

end Element

/-! ## Integral Darboux polarization

When the base module splits as two additive coordinates, the one-sided
pairing cocycle has the desired alternating form as its commutator over any
additive coefficient group. This avoids the `1 / 2` used by the symmetric BCH
cocycle.
-/

variable {P : Type u} {Q : Type u}
variable [AddCommGroup P] [AddCommGroup Q]

/-- The Darboux cocycle `((p,q),(p',q')) ↦ β(p,q')`. -/
def darbouxCocycle (β : P →+ Q →+ R) :
    (P × Q) →+ (P × Q) →+ R where
  toFun x :=
    { toFun := fun y => β x.1 y.2
      map_zero' := by simp
      map_add' := by intro y z; simp }
  map_zero' := by ext y; simp
  map_add' := by intro x y; ext z; simp

/-- The alternating form obtained by antisymmetrizing the Darboux cocycle. -/
def darbouxAlternatingForm (β : P →+ Q →+ R) (x y : P × Q) : R :=
  β x.1 y.2 - β y.1 x.2

/-- The integral Darboux central extension has the exact alternating
commutator, with no division by two. -/
theorem darboux_commutator_eq (β : P →+ Q →+ R)
    (a b : Element (darbouxCocycle β)) :
    a * b * a⁻¹ * b⁻¹ =
      ⟨0, darbouxAlternatingForm β a.base b.base⟩ := by
  rw [Element.commutator_eq]
  rfl

end InfoGeometry.Algebra.BiadditiveCentralExtension
