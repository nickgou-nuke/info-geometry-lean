/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FinitePointedGamma
import InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Ordered external products of finite Gamma coefficients

Finite pointed maps are represented on their active coordinates by partial
maps. Their paired map sends a pair to the basepoint as soon as either
component does. Fiberwise addition commutes with the ordered external product
in every semiring, including noncommutative semirings.

These are coefficient-level naturality and coherence identities. This file
does not identify the pointwise product with a Day convolution, construct a
monoidal structure on `Pointed`, or claim a full bundled Gamma-ring.
-/

noncomputable section

namespace InfoGeometry.Categorical.FinitePointedGammaProduct

open InfoGeometry.Categorical.FinitePointedGamma
open scoped BigOperators

variable {α β γ δ ε A : Type*}

/-- The active-coordinate map induced by smashing two pointed maps. -/
def pairPartial (f : α → Option β) (g : γ → Option δ)
    (p : α × γ) : Option (β × δ) :=
  (f p.1).bind fun x => (g p.2).bind fun y => some (x, y)

@[simp] theorem pairPartial_eq_some
    (f : α → Option β) (g : γ → Option δ) (p : α × γ) (q : β × δ) :
    pairPartial f g p = some q ↔ f p.1 = some q.1 ∧ g p.2 = some q.2 := by
  cases hf : f p.1 <;> cases hg : g p.2 <;>
    simp [pairPartial, hf, hg, Prod.ext_iff]

/-- The left coefficient multiplies the right coefficient, in that order. -/
def external [Mul A] (u : α → A) (v : β → A) : α × β → A :=
  fun p => u p.1 * v p.2

/-- Fiberwise coarse-graining respects the ordered external product. The
proof uses distributivity, without commuting the two coefficient families. -/
theorem push_external [Fintype α] [Fintype γ]
    [DecidableEq β] [DecidableEq δ] [Semiring A]
    (f : α → Option β) (g : γ → Option δ) (u : α → A) (v : γ → A) :
    push (pairPartial f g) (external u v) =
      external (push f u) (push g v) := by
  classical
  funext q
  change (∑ p : α × γ,
      if pairPartial f g p = some q then u p.1 * v p.2 else 0) =
    (∑ i, if f i = some q.1 then u i else 0) *
      (∑ j, if g j = some q.2 then v j else 0)
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hf : f i = some q.1 <;> by_cases hg : g j = some q.2 <;>
    simp [pairPartial_eq_some, hf, hg]

/-- Associativity is compatible with the native product associator. -/
theorem external_assoc [Semiring A]
    (u : α → A) (v : β → A) (w : γ → A) :
    external (external u v) w =
      fun p => external u (external v w) ((Equiv.prodAssoc α β γ) p) := by
  funext p
  exact mul_assoc (u p.1.1) (v p.1.2) (w p.2)

/-- The one-coordinate multiplicative unit acts on the left. -/
theorem external_one_left [Semiring A] (u : α → A) :
    external (fun _ : Unit => (1 : A)) u = fun p => u p.2 := by
  funext p
  exact one_mul (u p.2)

/-- The one-coordinate multiplicative unit acts on the right. -/
theorem external_one_right [Semiring A] (u : α → A) :
    external u (fun _ : Unit => (1 : A)) = fun p => u p.1 := by
  funext p
  exact mul_one (u p.1)

/-- Interchanging the two families really changes the result for full
real matrix coefficients. Symmetry of an ambient indexing category does
not force the coefficient multiplication to commute. -/
theorem external_nonsymmetric_matrix_witness :
    ∃ u v : Unit → Matrix (Fin 2) (Fin 2) ℝ,
      external u v ≠ fun p => external v u p.swap := by
  let a := InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness.matrixUnit01
  let b := InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness.matrixUnit10
  refine ⟨fun _ => a, fun _ => b, ?_⟩
  intro h
  have hab := congrFun h ((), ())
  change a * b = b * a at hab
  exact InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness.matrix_units_noncommute hab

end InfoGeometry.Categorical.FinitePointedGammaProduct

end
