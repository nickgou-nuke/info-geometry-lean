/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.OperatorExteriorAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
set_option autoImplicit false

/-! # When left weighting preserves a noncommutative derivation

The exact condition is annihilation of the derivation's image by commutators.
A right-invertible value of the derivation makes centrality necessary as well
as sufficient. No commutativity of the ambient algebra is assumed.
-/

namespace InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation

variable {R A : Type*} [Ring R] [Ring A] [Module R A]

/-- Exact Leibniz criterion for weighting by an element of the ambient algebra. -/
theorem left_weight_leibniz_iff (D : OpDerivation R A) (K : A) :
    (∀ x y, K * D (x * y) = (K * D x) * y + x * (K * D y)) ↔
      ∀ x y, (K * x - x * K) * D y = 0 := by
  have defect (x y : A) :
      K * D (x * y) - ((K * D x) * y + x * (K * D y)) =
        (K * x - x * K) * D y := by
    rw [D.leibniz]
    noncomm_ring
  constructor
  · intro h x y
    rw [← defect, h x y, sub_self]
  · intro h x y
    apply sub_eq_zero.mp
    rw [defect, h x y]

/-- A right-invertible value detects every commutator of the weight. -/
theorem left_weight_leibniz_iff_central (D : OpDerivation R A) (K y z : A)
    (hyz : D y * z = 1) :
    (∀ x w, K * D (x * w) = (K * D x) * w + x * (K * D w)) ↔
      ∀ x, Commute K x := by
  rw [left_weight_leibniz_iff]
  constructor
  · intro h x
    have hz := congrArg (fun a : A => a * z) (h x y)
    rw [mul_assoc, hyz, mul_one, zero_mul] at hz
    exact sub_eq_zero.mp hz
  · intro h x w
    rw [(h x).eq, sub_self, zero_mul]

/-- Bundle the weighted linear map using the exact image-annihilation condition. -/
def leftWeighted [SMulCommClass R A A] (D : OpDerivation R A) (K : A)
    (h : ∀ x y, (K * x - x * K) * D y = 0) : OpDerivation R A where
  toLinearMap :=
    { toFun := fun x => K * D x
      map_add' := by intro x y; rw [D.map_add, mul_add]
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, D.map_smul, mul_smul_comm] }
  leibniz' := (left_weight_leibniz_iff D K).2 h

@[simp] theorem leftWeighted_apply [SMulCommClass R A A] (D : OpDerivation R A) (K : A)
    (h : ∀ x y, (K * x - x * K) * D y = 0) (x : A) :
    leftWeighted D K h x = K * D x := rfl

/-! A finite coefficient frame has a commutator defect that can cancel across
directions.  The identity below is the order-sensitive expansion underlying
that criterion; it retains both coefficient derivatives and the commutator
of the base derivations. -/

/-- Exact commutator of two left-weighted derivations, with all
order-sensitive terms retained. -/
theorem weighted_commutator_expansion (D E : OpDerivation R A) (a b x : A) :
    a * D (b * E x) - b * E (a * D x) =
      (a * D b) * E x - (b * E a) * D x +
        (a * b) * (D (E x) - E (D x)) +
        (a * b - b * a) * E (D x) := by
  rw [D.leibniz, E.leibniz]
  noncomm_ring

/-- When the weights commute and the base derivations agree on the tested
value, only the first-order coefficient-derivative terms remain. -/
theorem weighted_commutator_of_commute (D E : OpDerivation R A) (a b x : A)
    (hab : Commute a b) (hDE : D (E x) = E (D x)) :
    a * D (b * E x) - b * E (a * D x) =
      (a * D b) * E x - (b * E a) * D x := by
  rw [weighted_commutator_expansion, hDE, hab.eq]
  noncomm_ring

section Finite

variable {ι : Type*} [Fintype ι] [SMulCommClass R A A]

/-- The native linear endomorphism defined by a finite coefficient frame. -/
def frameOperator (D : ι → OpDerivation R A) (w : ι → A) : Module.End R A :=
  ∑ i, (LinearMap.mulLeft R (w i)).comp (D i).toLinearMap

@[simp] theorem frameOperator_apply (D : ι → OpDerivation R A) (w : ι → A) (x : A) :
    frameOperator D w x = ∑ i, w i * D i x := by
  simp only [frameOperator, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply]

/-- The full contracted Leibniz defect, including cancellation between
different frame directions. -/
theorem frameOperator_leibniz_defect (D : ι → OpDerivation R A) (w : ι → A)
    (x y : A) :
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

/-- A finite weighted frame is a derivation exactly when its contracted
commutator defect vanishes; termwise centrality is not assumed. -/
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

/-- Package a finite coefficient frame as a derivation after its exact
contracted Leibniz condition has been established. -/
def frameDerivation (D : ι → OpDerivation R A) (w : ι → A)
    (h : ∀ x y, ∑ i, (w i * x - x * w i) * D i y = 0) : OpDerivation R A where
  toLinearMap := frameOperator D w
  leibniz' := (frameOperator_leibniz_iff D w).2 h

@[simp] theorem frameDerivation_apply (D : ι → OpDerivation R A) (w : ι → A)
    (h : ∀ x y, ∑ i, (w i * x - x * w i) * D i y = 0) (x : A) :
    frameDerivation D w h x = ∑ i, w i * D i x :=
  frameOperator_apply D w x

end Finite

end InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation

#print axioms InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation.weighted_commutator_expansion
#print axioms InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation.frameOperator_leibniz_defect
#print axioms InfoGeometry.OperatorAlgebra.ExteriorAlgebra.OpDerivation.frameOperator_leibniz_iff
