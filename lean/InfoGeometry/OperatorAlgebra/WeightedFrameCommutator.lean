/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.WeightedDerivationCriterion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Finite operator frames and their differential defects

Weights in a noncommutative algebra do not automatically preserve derivations.
This file extends the existing single-weight criterion to a finite native
`Module.End`, retaining cancellation in the contracted defect. The commutator
expansion separately retains derivatives of coefficients, the commutator of the
base derivations, and a second-order coefficient-commutator term.

These are identities of differential operators on an algebra. Geometric torsion
requires a connection; its native manifold variation is owned separately by
`InfoGeometry.Geometry.DeformedConnectionTorsion`.
-/

open scoped BigOperators

namespace InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation.FrameCommutator

variable {R A ι : Type*} [Ring R] [Ring A] [Module R A]

/-- Exact commutator of two left-weighted derivations, with all order-sensitive terms. -/
theorem weighted_commutator_expansion (D E : OpDerivation R A) (a b x : A) :
    a * D (b * E x) - b * E (a * D x) =
      (a * D b) * E x - (b * E a) * D x +
        (a * b) * (D (E x) - E (D x)) +
        (a * b - b * a) * E (D x) := by
  rw [D.leibniz, E.leibniz]
  noncomm_ring

/-- Commuting coefficients and commuting base directions leave the first-order terms. -/
theorem weighted_commutator_of_commute (D E : OpDerivation R A) (a b x : A)
    (hab : Commute a b) (hDE : D (E x) = E (D x)) :
    a * D (b * E x) - b * E (a * D x) =
      (a * D b) * E x - (b * E a) * D x := by
  simp only [weighted_commutator_expansion, hDE, hab.eq, sub_self,
    mul_zero, zero_mul, add_zero]

section Finite

variable [Fintype ι] [SMulCommClass R A A]

/-- The native linear endomorphism defined by a finite coefficient frame. -/
def frameOperator (D : ι → OpDerivation R A) (w : ι → A) : Module.End R A :=
  ∑ i, (LinearMap.mulLeft R (w i)).comp (D i).toLinearMap

@[simp] theorem frameOperator_apply (D : ι → OpDerivation R A) (w : ι → A) (x : A) :
    frameOperator D w x = ∑ i, w i * D i x := by
  simp only [frameOperator, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

/-- The whole contracted commutator, rather than one summand, measures the Leibniz defect. -/
theorem frameOperator_leibniz_defect (D : ι → OpDerivation R A) (w : ι → A) (x y : A) :
    frameOperator D w (x * y) -
        (frameOperator D w x * y + x * frameOperator D w y) =
      ∑ i, (w i * x - x * w i) * D i y := by
  calc
    _ = ∑ i, (w i * D i (x * y) -
        ((w i * D i x) * y + x * (w i * D i y))) := by
      simp only [frameOperator_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [(D i).leibniz]
      noncomm_ring

/-- Exact finite-frame derivation criterion, including cancellation between directions. -/
theorem frameOperator_leibniz_iff (D : ι → OpDerivation R A) (w : ι → A) :
    (∀ x y, frameOperator D w (x * y) =
      frameOperator D w x * y + x * frameOperator D w y) ↔
      ∀ x y, ∑ i, (w i * x - x * w i) * D i y = 0 := by
  constructor
  · intro h x y
    rw [← frameOperator_leibniz_defect, h x y, sub_self]
  · intro h x y
    apply sub_eq_zero.mp
    rw [frameOperator_leibniz_defect, h x y]

/-- Bundle the frame only after proving its exact contracted Leibniz condition. -/
def frameDerivation (D : ι → OpDerivation R A) (w : ι → A)
    (h : ∀ x y, ∑ i, (w i * x - x * w i) * D i y = 0) : OpDerivation R A where
  toLinearMap := frameOperator D w
  leibniz' := (frameOperator_leibniz_iff D w).2 h

@[simp] theorem frameDerivation_apply (D : ι → OpDerivation R A) (w : ι → A)
    (h : ∀ x y, ∑ i, (w i * x - x * w i) * D i y = 0) (x : A) :
    frameDerivation D w h x = ∑ i, w i * D i x :=
  frameOperator_apply D w x

end Finite

end InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation.FrameCommutator
