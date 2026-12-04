/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul

/-!
# Convolution on the finite pair groupoid

The pair groupoid on a type has one arrow from each object to every other
object.  A coefficient function on its arrows is therefore a two-index
kernel, and convolution sums over the middle object.  This file constructs
the groupoid and proves the finite convolution laws.  It makes no measured,
topological, or von Neumann algebra claim.
-/

namespace InfoGeometry.Categorical.FinitePairGroupoidConvolution

open CategoryTheory

universe u

/-- Objects of the pair groupoid, kept distinct from the underlying object
type so that this file can install its own category structure. -/
structure PairGroupoid (α : Type u) where
  point : α

variable {α : Type u}

/-- There is exactly one arrow between every ordered pair of objects. -/
instance : Category (PairGroupoid α) where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl

instance : Groupoid (PairGroupoid α) where
  inv _ := PUnit.unit
  inv_comp := by intros; rfl
  comp_inv := by intros; rfl

/-- Coefficients on pair-groupoid arrows, represented by their source and
target objects. -/
abbrev Kernel (R : Type*) := α → α → R

/-- A coefficient kernel is the same carrier as a matrix with row source and
column target. -/
def toMatrix {R : Type*} (f : Kernel (α := α) R) : Matrix α α R := f

theorem toMatrix_injective {R : Type*} :
    Function.Injective (toMatrix (α := α) (R := R)) := by
  intro f g h
  exact h

variable [Fintype α]

/-- Finite groupoid convolution: compose through each possible middle object. -/
def convolution {R : Type*} [Semiring R]
    (f g : Kernel (α := α) R) : Kernel (α := α) R :=
  fun x z => ∑ y, f x y * g y z

/-- The pair-groupoid convolution is matrix multiplication with the same
source/target convention. -/
theorem convolution_eq_matrix_mul {R : Type*} [Semiring R]
    (f g : Kernel (α := α) R) :
    toMatrix f * toMatrix g = toMatrix (convolution f g) := by
  ext x z
  change (toMatrix f * toMatrix g) x z = ∑ y, f x y * g y z
  rw [Matrix.mul_apply]
  rfl

/-- Associativity of finite pair-groupoid convolution follows from the actual
finite sum and the matrix multiplication associativity theorem. -/
theorem convolution_assoc {R : Type*} [Semiring R]
    (f g h : Kernel (α := α) R) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  have hmat : toMatrix (convolution (convolution f g) h) =
      toMatrix (convolution f (convolution g h)) := by
    calc
      toMatrix (convolution (convolution f g) h) =
          toMatrix (convolution f g) * toMatrix h :=
            (convolution_eq_matrix_mul (convolution f g) h).symm
      _ = (toMatrix f * toMatrix g) * toMatrix h := by
            rw [(convolution_eq_matrix_mul f g).symm]
      _ = toMatrix f * (toMatrix g * toMatrix h) := mul_assoc _ _ _
      _ = toMatrix f * toMatrix (convolution g h) := by
            rw [(convolution_eq_matrix_mul g h).symm]
      _ = toMatrix (convolution f (convolution g h)) :=
            convolution_eq_matrix_mul f (convolution g h)
  exact toMatrix_injective hmat

/-- The diagonal delta kernel acts as the identity for convolution. -/
def identityKernel {R : Type*} [Zero R] [One R] [DecidableEq α] :
    Kernel (α := α) R :=
  fun x y => if x = y then 1 else 0

theorem identityKernel_convolution {R : Type*} [Semiring R] [DecidableEq α]
    (f : Kernel (α := α) R) :
    convolution (identityKernel (α := α) (R := R)) f = f := by
  funext x
  funext z
  simp [convolution, identityKernel]

theorem convolution_identityKernel {R : Type*} [Semiring R] [DecidableEq α]
    (f : Kernel (α := α) R) :
    convolution f (identityKernel (α := α) (R := R)) = f := by
  funext x
  funext z
  simp [convolution, identityKernel]

end InfoGeometry.Categorical.FinitePairGroupoidConvolution

#print axioms InfoGeometry.Categorical.FinitePairGroupoidConvolution.convolution_assoc
