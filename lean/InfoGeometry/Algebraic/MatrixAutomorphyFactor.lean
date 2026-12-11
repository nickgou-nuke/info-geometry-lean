/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/Algebraic/MatrixAutomorphyFactor.lean

Matrix-valued automorphy factors for the higher-rank Cartan towers.
No complex imports.
-/

import InfoGeometry.Algebraic.CartanCocycle
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.Cartan

/-- Matrix/group-valued automorphy factor over a group action. -/
structure MatrixAutomorphyFactor
    (G X A : Type*)
    [Group G] [MulAction G X] [Monoid A] where
  toFun : G → X → A
  map_one : ∀ x, toFun 1 x = 1
  map_mul : ∀ g h x, toFun (g * h) x = toFun g (h • x) * toFun h x

instance
    {G X A : Type*}
    [Group G] [MulAction G X] [Monoid A] :
    CoeFun (MatrixAutomorphyFactor G X A) (fun _ => G → X → A) where
  coe J := J.toFun

namespace MatrixAutomorphyFactor

/-- A nontrivial cocycle for the regular action of `Multiplicative ℤ` on itself.
This explicitly constructs an inhabitant of the generic automorphy-factor
carrier using the acting group element as its value. -/
def regularGroupAutomorphyFactor :
    MatrixAutomorphyFactor (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ) where
  toFun g _ := g
  map_one _ := rfl
  map_mul _ _ _ := rfl

/-- Raw squaring is not a group homomorphism on noncommutative matrices.
The off-diagonal entry distinguishes `(M₁ M₂)^2` from `M₁^2 M₂^2`. -/
theorem matrix2_raw_square_not_multiplicative :
    let M₁ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
    let M₂ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
    (M₁ * M₂) ^ 2 ≠ M₁ ^ 2 * M₂ ^ 2 := by
  intro M₁ M₂ h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  norm_num [pow_two, M₁, M₂, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- These explicit integral matrices do not commute. -/
theorem matrix2_noncommute :
    ∃ M1 M2 : Matrix (Fin 2) (Fin 2) ℤ, M1 * M2 ≠ M2 * M1 := by
  let M1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
  let M2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]
  refine ⟨M1, M2, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [M1, M2, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Inverting the group argument and the value of a right-twisted
automorphy factor converts its cocycle law into the corresponding
left-twisted law for the inverse-pullback action.  In elementwise form, the
action on functions is `F ↦ (x ↦ F (g⁻¹ • x))`:

`J((g*h)⁻¹,x)⁻¹ = J(g⁻¹,x)⁻¹ * J(h⁻¹,g⁻¹ • x)⁻¹`.

This is a statement about the common non-Abelian cocycle pattern; it does not
identify a Siegel automorphy factor with a Connes Radon--Nikodym cocycle. -/
theorem inverse_pullback_cocycle
    {G X A : Type*} [Group G] [MulAction G X] [Group A]
    (J : MatrixAutomorphyFactor G X A) (g h : G) (x : X) :
    (J ((g * h)⁻¹) x)⁻¹ =
      (J (g⁻¹) x)⁻¹ * (J (h⁻¹) (g⁻¹ • x))⁻¹ := by
  rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by group]
  rw [J.map_mul]
  simp only [mul_inv_rev]

/-- The inverse pullback on functions is a left action: `g` acts by
precomposition with `x ↦ g⁻¹ • x`.  This is the action needed to interpret
`inverse_pullback_cocycle` as a left 1-cocycle in the function algebra. -/
theorem inverse_pullback_function_action
    {G X Y : Type*} [Group G]
    (act : G → X → X)
    (h_act_one : ∀ x, act (1 : G) x = x)
    (h_act_mul : ∀ g h x, act (g * h) x = act g (act h x))
    : (∀ (F : X → Y) x, F (act (1 : G)⁻¹ x) = F x) ∧
      (∀ g h (F : X → Y) x,
        F (act ((g * h)⁻¹) x) = F (act h⁻¹ (act g⁻¹ x))) := by
  constructor
  · intro F x
    rw [inv_one, h_act_one]
  · intro g h F x
    rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by group]
    rw [h_act_mul]

/-- Converse handedness conversion.  If `K` satisfies the left-twisted law
`K (g*h) x = K g x * K h (g⁻¹ • x)`, then its inverse-opposite
`J g x = (K (g⁻¹) x)⁻¹` satisfies the right-twisted automorphy law. -/
theorem pullback_cocycle_to_right
    {G X A : Type*} [Group G] [MulAction G X] [Group A]
    (K : G → X → A)
    (hK_left : ∀ g h x, K (g * h) x = K g x * K h (g⁻¹ • x))
    (g h : G) (x : X) :
    (K ((g * h)⁻¹) x)⁻¹ =
      (K (g⁻¹) (h • x))⁻¹ * (K (h⁻¹) x)⁻¹ := by
  rw [show (g * h)⁻¹ = h⁻¹ * g⁻¹ by group]
  rw [hK_left h⁻¹ g⁻¹ x]
  simp only [mul_inv_rev, inv_inv]

/-- The inverse-opposite conversion is involutive on the cocycle values. -/
theorem inverse_pullback_involutive
    {G X A : Type*} [Group G] [MulAction G X] [Group A]
    (J : G → X → A) (g : G) (x : X) :
    (((J ((g⁻¹)⁻¹) x)⁻¹)⁻¹) = J g x := by
  simp

/-- A group homomorphism preserves a left-twisted cocycle law. -/
theorem map_left_cocycle
    {G X A B : Type*} [Group G] [MulAction G X] [Group A] [Group B]
    (K : G → X → A)
    (hK : ∀ g h x, K (g * h) x = K g x * K h (g⁻¹ • x))
    (ρ : A →* B) (g h : G) (x : X) :
    ρ (K (g * h) x) = ρ (K g x) * ρ (K h (g⁻¹ • x)) := by
  calc
    ρ (K (g * h) x) = ρ (K g x * K h (g⁻¹ • x)) := congrArg ρ (hK g h x)
    _ = ρ (K g x) * ρ (K h (g⁻¹ • x)) := ρ.map_mul _ _

/-- Pull back a matrix automorphy factor along an equivariant group homomorphism. -/
def pullback
    {G H X A : Type*} [Group G] [Group H]
    [MulAction G X] [MulAction H X] [Monoid A]
    (J : MatrixAutomorphyFactor H X A)
    (φ : G →* H)
    (hact : ∀ (g : G) (x : X), φ g • x = g • x) :
    MatrixAutomorphyFactor G X A where
  toFun g x := J (φ g) x
  map_one x := by simpa using J.map_one x
  map_mul g h x := by
    calc
      J (φ (g * h)) x = J (φ g * φ h) x := by rw [φ.map_mul]
      _ = J (φ g) ((φ h) • x) * J (φ h) x := J.map_mul (φ g) (φ h) x
      _ = J (φ g) (h • x) * J (φ h) x := by simp [hact h x]

/-- Read an automorphy factor through a monoid homomorphism. -/
def toRotorCocycle
    {G X A R : Type*} [Group G] [MulAction G X] [Monoid A] [Monoid R]
    (J : MatrixAutomorphyFactor G X A) (weightReadout : A →* R) :
    CartanRotorCocycle G X R where
  toFun g x := weightReadout (J g x)
  map_one x := by rw [J.map_one x]; exact weightReadout.map_one
  map_mul g h x := by rw [J.map_mul g h x]; exact weightReadout.map_mul _ _

/-- Read a cocycle through any monoid homomorphism, including scalar characters. -/
def map {G X A R : Type*} [Group G] [MulAction G X] [Monoid A] [Monoid R]
    (J : MatrixAutomorphyFactor G X A) (ρ : A →* R) :
    MatrixAutomorphyFactor G X R where
  toFun g x := ρ (J g x)
  map_one x := by
    rw [J.map_one]
    exact ρ.map_one
  map_mul g h x := by
    rw [J.map_mul]
    exact ρ.map_mul _ _

section Slash

variable {G X B V : Type*} [Group G] [MulAction G X]
  [Group B] [MulAction B V]

/-- Twisted pullback for an already certified group-valued automorphy factor. -/
def slash (J : MatrixAutomorphyFactor G X B) (f : X → V) (g : G) : X → V :=
  fun x => (J g x)⁻¹ • f (g • x)

@[simp] theorem slash_one (J : MatrixAutomorphyFactor G X B) (f : X → V) :
    J.slash f 1 = f := by
  funext x
  simp [slash, J.map_one]

/-- The two inverse factors reverse order, giving the right slash-action law. -/
theorem slash_mul (J : MatrixAutomorphyFactor G X B) (f : X → V) (g h : G) :
    J.slash (J.slash f g) h = J.slash f (g * h) := by
  funext x
  simp only [slash, J.map_mul, mul_inv_rev, mul_smul]

end Slash

end MatrixAutomorphyFactor

end InfoGeometry.Algebraic.Cartan
