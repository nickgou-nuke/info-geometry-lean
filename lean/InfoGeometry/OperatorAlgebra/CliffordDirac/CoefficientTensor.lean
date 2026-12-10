/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Ordered coefficient and Clifford channels

The two tensor factors are native associative algebras. Their mutual
commutation follows from the native tensor product multiplication; neither
factor is assumed commutative. Doubled identities avoid division by two.

The finite Clifford-frame formula retains the full contracted coefficient
commutator channel. It makes no claim that one nonzero summand forces the
sum to be nonzero.
-/

public section

namespace InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor

open scoped BigOperators TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

section CommonRing

variable {C : Type*} [Ring C]

/-- Only the two cross commutations used by these ordered products are needed. -/
theorem two_anticommutator_mul (x y g h : C)
    (hgy : Commute g y) (hhx : Commute h x) :
    2 • ((x * g) * (y * h) + (y * h) * (x * g)) =
      (x * y + y * x) * (g * h + h * g) + ⁅x, y⁆ * ⁅g, h⁆ := by
  have hforward : (x * g) * (y * h) = (x * y) * (g * h) := by
    calc
      (x * g) * (y * h) = x * (g * y) * h := by noncomm_ring
      _ = x * (y * g) * h := by rw [hgy.eq]
      _ = (x * y) * (g * h) := by noncomm_ring
  have hreverse : (y * h) * (x * g) = (y * x) * (h * g) := by
    calc
      (y * h) * (x * g) = y * (h * x) * g := by noncomm_ring
      _ = y * (x * h) * g := by rw [hhx.eq]
      _ = (y * x) * (h * g) := by noncomm_ring
  rw [hforward, hreverse]
  simp only [two_nsmul, Ring.lie_def]
  noncomm_ring

/-- The bracket has a symmetric-coefficient channel and an antisymmetric one. -/
theorem two_lie_mul (x y g h : C)
    (hgy : Commute g y) (hhx : Commute h x) :
    2 • ⁅x * g, y * h⁆ =
      (x * y + y * x) * ⁅g, h⁆ + ⁅x, y⁆ * (g * h + h * g) := by
  have hforward : (x * g) * (y * h) = (x * y) * (g * h) := by
    calc
      (x * g) * (y * h) = x * (g * y) * h := by noncomm_ring
      _ = x * (y * g) * h := by rw [hgy.eq]
      _ = (x * y) * (g * h) := by noncomm_ring
  have hreverse : (y * h) * (x * g) = (y * x) * (h * g) := by
    calc
      (y * h) * (x * g) = y * (h * x) * g := by noncomm_ring
      _ = y * (x * h) * g := by rw [hhx.eq]
      _ = (y * x) * (h * g) := by noncomm_ring
  simp only [Ring.lie_def, hforward, hreverse, two_nsmul]
  noncomm_ring

end CommonRing

section Tensor

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B]
  [Algebra R A] [Algebra R B]

/-- Native tensor multiplication supplies the cross commutation automatically. -/
theorem two_anticommutator_tmul (x y : A) (g h : B) :
    2 • ((x ⊗ₜ[R] g : A ⊗[R] B) * (y ⊗ₜ[R] h) +
        (y ⊗ₜ[R] h) * (x ⊗ₜ[R] g)) =
      (x * y + y * x) ⊗ₜ[R] (g * h + h * g) +
        ⁅x, y⁆ ⊗ₜ[R] ⁅g, h⁆ := by
  simp only [Ring.lie_def, two_nsmul, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- Division-free Lie--Jordan decomposition of a bracket of pure tensors. -/
theorem two_lie_tmul (x y : A) (g h : B) :
    2 • ⁅(x ⊗ₜ[R] g : A ⊗[R] B), y ⊗ₜ[R] h⁆ =
      (x * y + y * x) ⊗ₜ[R] ⁅g, h⁆ +
        ⁅x, y⁆ ⊗ₜ[R] (g * h + h * g) := by
  simp only [Ring.lie_def, two_nsmul, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub]
  abel

/-- Commuting elements in the right factor leave precisely the ordered
coefficient bracket, with no division or nonvanishing assertion. -/
theorem lie_tmul_of_commute (x y : A) (g h : B) (hgh : Commute g h) :
    ⁅(x ⊗ₜ[R] g : A ⊗[R] B), y ⊗ₜ[R] h⁆ =
      ⁅x, y⁆ ⊗ₜ[R] (g * h) := by
  simp only [Ring.lie_def, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.sub_tmul]
  simp only [hgh.eq]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite coefficient contractions preserve both ordered channels. -/
theorem two_anticommutator_sum_tmul
    (x : ι → A) (g : ι → B) (y : κ → A) (h : κ → B) :
    2 • ((∑ i, (x i ⊗ₜ[R] g i : A ⊗[R] B)) * (∑ j, y j ⊗ₜ[R] h j) +
        (∑ j, y j ⊗ₜ[R] h j) * (∑ i, x i ⊗ₜ[R] g i)) =
      ∑ i, ∑ j, ((x i * y j + y j * x i) ⊗ₜ[R] (g i * h j + h j * g i) +
        ⁅x i, y j⁆ ⊗ₜ[R] ⁅g i, h j⁆) := by
  have hforward :
      (∑ i, (x i ⊗ₜ[R] g i : A ⊗[R] B)) * (∑ j, y j ⊗ₜ[R] h j) =
        ∑ i, ∑ j, (x i ⊗ₜ[R] g i) * (y j ⊗ₜ[R] h j) :=
    Fintype.sum_mul_sum _ _
  have hreverse :
      (∑ j, (y j ⊗ₜ[R] h j : A ⊗[R] B)) * (∑ i, x i ⊗ₜ[R] g i) =
        ∑ i, ∑ j, (y j ⊗ₜ[R] h j) * (x i ⊗ₜ[R] g i) := by
    rw [Fintype.sum_mul_sum]
    exact Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, 2 • ((x i ⊗ₜ[R] g i : A ⊗[R] B) * (y j ⊗ₜ[R] h j) +
        (y j ⊗ₜ[R] h j) * (x i ⊗ₜ[R] g i)) := by
      rw [hforward, hreverse]
      simp only [two_nsmul, Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact two_anticommutator_tmul (x i) (y j) (g i) (h j)

/-- The bracket of finite sums has the same two channels, with the symmetric
and antisymmetric Clifford factors exchanged. -/
theorem two_lie_sum_tmul
    (x : ι → A) (g : ι → B) (y : κ → A) (h : κ → B) :
    2 • ⁅(∑ i, (x i ⊗ₜ[R] g i : A ⊗[R] B)), ∑ j, y j ⊗ₜ[R] h j⁆ =
      ∑ i, ∑ j, ((x i * y j + y j * x i) ⊗ₜ[R] ⁅g i, h j⁆ +
        ⁅x i, y j⁆ ⊗ₜ[R] (g i * h j + h j * g i)) := by
  have hforward :
      (∑ i, (x i ⊗ₜ[R] g i : A ⊗[R] B)) * (∑ j, y j ⊗ₜ[R] h j) =
        ∑ i, ∑ j, (x i ⊗ₜ[R] g i) * (y j ⊗ₜ[R] h j) :=
    Fintype.sum_mul_sum _ _
  have hreverse :
      (∑ j, (y j ⊗ₜ[R] h j : A ⊗[R] B)) * (∑ i, x i ⊗ₜ[R] g i) =
        ∑ i, ∑ j, (y j ⊗ₜ[R] h j) * (x i ⊗ₜ[R] g i) := by
    rw [Fintype.sum_mul_sum]
    exact Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, 2 • ⁅(x i ⊗ₜ[R] g i : A ⊗[R] B), y j ⊗ₜ[R] h j⁆ := by
      simp only [Ring.lie_def]
      rw [hforward, hreverse]
      simp only [two_nsmul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact two_lie_tmul (x i) (y j) (g i) (h j)

end Tensor

section Clifford

variable {R A V : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup V] [Module R V]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Clifford anticommutator is the native polar form; its companion
coefficient-commutator channel remains an exact part of the contraction. -/
theorem two_anticommutator_clifford_frame (Q : QuadraticForm R V)
    (x : ι → A) (u : ι → V) (y : κ → A) (v : κ → V) :
    2 • ((∑ i, (x i ⊗ₜ[R] CliffordAlgebra.ι Q (u i) : A ⊗[R] CliffordAlgebra Q)) *
        (∑ j, y j ⊗ₜ[R] CliffordAlgebra.ι Q (v j)) +
      (∑ j, y j ⊗ₜ[R] CliffordAlgebra.ι Q (v j)) *
        (∑ i, x i ⊗ₜ[R] CliffordAlgebra.ι Q (u i))) =
      ∑ i, ∑ j, ((x i * y j + y j * x i) ⊗ₜ[R]
        algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q (u i) (v j)) +
        ⁅x i, y j⁆ ⊗ₜ[R] ⁅CliffordAlgebra.ι Q (u i), CliffordAlgebra.ι Q (v j)⁆) := by
  simpa only [CliffordAlgebra.ι_mul_ι_add_swap] using
    two_anticommutator_sum_tmul (R := R) x (fun i => CliffordAlgebra.ι Q (u i))
      y (fun j => CliffordAlgebra.ι Q (v j))

/-- Squaring one operator-valued Clifford frame is the diagonal specialization
of its anticommutator, still without dividing by two. -/
theorem four_clifford_frame_square (Q : QuadraticForm R V)
    (x : ι → A) (u : ι → V) :
    4 • ((∑ i, (x i ⊗ₜ[R] CliffordAlgebra.ι Q (u i) : A ⊗[R] CliffordAlgebra Q)) *
        (∑ i, x i ⊗ₜ[R] CliffordAlgebra.ι Q (u i))) =
      ∑ i, ∑ j, ((x i * x j + x j * x i) ⊗ₜ[R]
        algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q (u i) (u j)) +
        ⁅x i, x j⁆ ⊗ₜ[R] ⁅CliffordAlgebra.ι Q (u i), CliffordAlgebra.ι Q (u j)⁆) := by
  have hfour (z : A ⊗[R] CliffordAlgebra Q) : 4 • z = 2 • (z + z) := by
    change (2 + 2 : ℕ) • z = 2 • (z + z)
    simp only [add_nsmul, two_nsmul]
  rw [hfour]
  exact two_anticommutator_clifford_frame Q x u x u

end Clifford

end InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor

#print axioms InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor.two_lie_tmul
#print axioms InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor.four_clifford_frame_square
