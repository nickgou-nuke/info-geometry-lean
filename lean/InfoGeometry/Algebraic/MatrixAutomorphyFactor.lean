/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebraic.CartanCocycle

/-!
# Matrix-valued automorphy factors

An ordered cocycle may be read through a representation or through a scalar
character. The slash law below retains the inverse order in a noncommutative
target group. Holomorphy and cusp conditions are separate analytic data.
-/

noncomputable section

namespace InfoGeometry.Algebraic.Cartan

/--
A generic matrix/group-valued automorphy factor over a group action.

This is the higher-rank replacement for a scalar denominator `cτ + d`.
The target `A` may later be instantiated by a matrix group, a metaplectic
cover, a compact Cartan factor, or a Clifford-unit subgroup.
-/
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

variable
    {G H X A R : Type*}
    [Group G] [Group H]
    [MulAction G X] [MulAction H X]
    [Monoid A] [Monoid R]

/--
Pull back a matrix automorphy factor along a group homomorphism.

The hypothesis `hsmul` says that the `G`-action is exactly the action induced
from the `H`-action through `φ`.
-/
def pullback
    (J : MatrixAutomorphyFactor H X A)
    (φ : G →* H)
    (hact : ∀ (g : G) (x : X), φ g • x = g • x) :
    MatrixAutomorphyFactor G X A where
  toFun g x := J (φ g) x
  map_one x := by
    simpa using J.map_one x
  map_mul g h x := by
    calc
      J (φ (g * h)) x = J (φ g * φ h) x := by rw [φ.map_mul]
      _ = J (φ g) ((φ h) • x) * J (φ h) x := J.map_mul (φ g) (φ h) x
      _ = J (φ g) (h • x) * J (φ h) x := by
            simp [hact h x]

/--
Convert a matrix automorphy factor into a rotor cocycle through a monoid
homomorphism.
-/
def toRotorCocycle
    (J : MatrixAutomorphyFactor G X A)
    (weightReadout : A →* R) :
    CartanRotorCocycle G X R where
  toFun g x := weightReadout (J g x)
  map_one x := by
    rw [J.map_one x]
    exact weightReadout.map_one
  map_mul g h x := by
    rw [J.map_mul g h x]
    exact weightReadout.map_mul _ _

/-- Read a cocycle through any monoid homomorphism, including scalar characters. -/
def map (J : MatrixAutomorphyFactor G X A) (ρ : A →* R) :
    MatrixAutomorphyFactor G X R where
  toFun g x := ρ (J g x)
  map_one x := by
    rw [J.map_one]
    exact ρ.map_one
  map_mul g h x := by
    rw [J.map_mul]
    exact ρ.map_mul _ _

end MatrixAutomorphyFactor

namespace MatrixAutomorphyFactor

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
