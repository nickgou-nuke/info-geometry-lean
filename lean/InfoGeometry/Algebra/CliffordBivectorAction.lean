/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Clifford bivectors act on vectors and form a Lie subalgebra

## Theorem contract

The carrier is Mathlib's native `CliffordAlgebra Q`; multiplication is its
associative, generally noncommutative product.  The unnormalized action theorem
holds over any commutative ring, without nondegeneracy or orthogonality.
Over `ℝ`, `bivector Q u v = (1 / 4) • [ι u, ι v]` acts on a vector `w` by
`B(v,w) • u - B(u,w) • v`, where `B = polar Q / 2`.  The bracket formula
proves that the *linear span* of these bivectors is closed, so it defines a
native `LieSubalgebra`.  A positive orthonormal pair also supplies an explicit
noncentrality witness for its internal phase `ι u * ι v`.

The only Clifford relations used are the native polarized anticommutator and
the square relation.  `CliffordAlgebra.Contraction` supplies the native
nontriviality instance used in the noncentrality theorem.

This does not construct spin groups, an isomorphism with an orthogonal Lie
algebra, supercharges, a super-Poincaré extension, or a physical spacetime.
In particular, no external scalar imaginary unit is introduced.

## Source search and provenance

Intake: `Pasted text(20261214-142851).txt`, lines 35–50 and 189–196.
The intake's choice `J = +(i / 4)[γ,γ]` and its displayed Lorentz bracket use
opposite sign conventions.  The real normalization here fixes the convention
by its explicit action on vectors.

Bounded source search: Mathlib's Clifford algebra subtree supplies
`ι_mul_ι_add_swap` and `ι_sq_scalar`, but no general bivector adjoint-action
theorem was found there.  Repository `CliffordGA.lean` already owns the square
and quarter-turn identities, and `KinematicLieAlgebra.lean` owns a coordinate
bracket for three pairwise orthogonal generators.  This file supplies the
coordinate-free action and the resulting span closure; it does not duplicate
those unit-square results.
-/

namespace InfoGeometry.Algebra.CliffordBivectorAction

open CliffordAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section General

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- The commutator of a vector product with a vector is again a vector.
The scalar coefficient is the *polar form*, which is twice the associated
bilinear form when `2` is invertible. -/
theorem product_commutator_vector (u v w : M) :
    ⁅ι Q u * ι Q v, ι Q w⁆ =
      QuadraticMap.polar Q v w • ι Q u -
        QuadraticMap.polar Q u w • ι Q v := by
  calc
    ⁅ι Q u * ι Q v, ι Q w⁆ =
        ι Q u * (ι Q v * ι Q w + ι Q w * ι Q v) -
          (ι Q u * ι Q w + ι Q w * ι Q u) * ι Q v := by
      rw [Ring.lie_def]
      noncomm_ring
    _ = ι Q u * algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q v w) -
          algebraMap R (CliffordAlgebra Q) (QuadraticMap.polar Q u w) * ι Q v := by
      rw [ι_mul_ι_add_swap, ι_mul_ι_add_swap]
    _ = QuadraticMap.polar Q v w • ι Q u -
          QuadraticMap.polar Q u w • ι Q v := by
      rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]

/-- The same identity with its output exhibited in the native generator range. -/
theorem product_commutator_vector_eq_ι (u v w : M) :
    ⁅ι Q u * ι Q v, ι Q w⁆ =
      ι Q (QuadraticMap.polar Q v w • u - QuadraticMap.polar Q u w • v) := by
  rw [product_commutator_vector, map_sub, map_smul, map_smul]

end General

noncomputable section Real

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (Q : QuadraticForm ℝ M)

/-- The real spin normalization of an oriented bivector. -/
def bivector (u v : M) : CliffordAlgebra Q :=
  (1 / 4 : ℝ) • ⁅ι Q u, ι Q v⁆

@[simp] theorem bivector_self (u : M) : bivector Q u u = 0 := by
  simp [bivector]

theorem bivector_swap (u v : M) : bivector Q v u = -bivector Q u v := by
  unfold bivector
  simp only [Ring.lie_def]
  module

/-- The normalization `1/4` produces the associated bilinear coefficients
`polar Q / 2`, with the sign fixed by the associative commutator convention. -/
theorem bivector_commutator_vector (u v w : M) :
    ⁅bivector Q u v, ι Q w⁆ =
      ((1 / 2 : ℝ) * QuadraticMap.polar Q v w) • ι Q u -
        ((1 / 2 : ℝ) * QuadraticMap.polar Q u w) • ι Q v := by
  change ⁅(1 / 4 : ℝ) • (ι Q u * ι Q v - ι Q v * ι Q u), ι Q w⁆ = _
  rw [smul_lie, sub_lie, product_commutator_vector, product_commutator_vector]
  module

/-- Coordinate-free closure of the normalized bivectors under commutators. -/
theorem bivector_bracket (u v w z : M) :
    ⁅bivector Q u v, bivector Q w z⁆ =
      ((1 / 2 : ℝ) * QuadraticMap.polar Q v w) • bivector Q u z -
        ((1 / 2 : ℝ) * QuadraticMap.polar Q u w) • bivector Q v z +
        ((1 / 2 : ℝ) * QuadraticMap.polar Q v z) • bivector Q w u -
        ((1 / 2 : ℝ) * QuadraticMap.polar Q u z) • bivector Q w v := by
  change ⁅bivector Q u v, (1 / 4 : ℝ) • ⁅ι Q w, ι Q z⁆⁆ = _
  rw [lie_smul, leibniz_lie, bivector_commutator_vector, bivector_commutator_vector]
  simp only [sub_lie, smul_lie, lie_sub, lie_smul]
  unfold bivector
  module

/-- The infinitesimal vector action is skew for the polar form.  This is the
algebraic metric-preservation identity; no smooth flow is assumed. -/
theorem bivector_vector_action_skew (u v w z : M) :
    QuadraticMap.polar Q
        (((1 / 2 : ℝ) * QuadraticMap.polar Q v w) • u -
          ((1 / 2 : ℝ) * QuadraticMap.polar Q u w) • v) z +
      QuadraticMap.polar Q w
        (((1 / 2 : ℝ) * QuadraticMap.polar Q v z) • u -
          ((1 / 2 : ℝ) * QuadraticMap.polar Q u z) • v) = 0 := by
  simp only [QuadraticMap.polar_sub_left, QuadraticMap.polar_smul_left,
    QuadraticMap.polar_sub_right, QuadraticMap.polar_smul_right, smul_eq_mul]
  rw [QuadraticMap.polar_comm Q w u, QuadraticMap.polar_comm Q w v]
  ring

/-- The linear span is taken before proving bracket closure. -/
def bivectorSpan : Submodule ℝ (CliffordAlgebra Q) :=
  Submodule.span ℝ (Set.range fun p : M × M => bivector Q p.1 p.2)

theorem bivector_mem_span (u v : M) : bivector Q u v ∈ bivectorSpan Q :=
  Submodule.subset_span ⟨(u, v), rfl⟩

/-- Closure extends from the generator formula to arbitrary finite linear
combinations by native span induction in both arguments. -/
theorem bivectorSpan_lie_mem {x y : CliffordAlgebra Q}
    (hx : x ∈ bivectorSpan Q) (hy : y ∈ bivectorSpan Q) :
    ⁅x, y⁆ ∈ bivectorSpan Q := by
  change x ∈ Submodule.span ℝ _ at hx
  change y ∈ Submodule.span ℝ _ at hy
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
      rcases hx with ⟨⟨u, v⟩, rfl⟩
      rcases hy with ⟨⟨w, z⟩, rfl⟩
      rw [bivector_bracket]
      exact (bivectorSpan Q).sub_mem
        ((bivectorSpan Q).add_mem
          ((bivectorSpan Q).sub_mem
            ((bivectorSpan Q).smul_mem _ (bivector_mem_span Q u z))
            ((bivectorSpan Q).smul_mem _ (bivector_mem_span Q v z)))
          ((bivectorSpan Q).smul_mem _ (bivector_mem_span Q w u)))
        ((bivectorSpan Q).smul_mem _ (bivector_mem_span Q w v))
  | zero_left y hy => simpa only [zero_lie] using (bivectorSpan Q).zero_mem
  | zero_right x hx => simpa only [lie_zero] using (bivectorSpan Q).zero_mem
  | add_left x y z _ _ _ hx hy =>
      rw [add_lie]
      exact (bivectorSpan Q).add_mem hx hy
  | add_right x y z _ _ _ hx hy =>
      rw [lie_add]
      exact (bivectorSpan Q).add_mem hx hy
  | smul_left r x y _ _ h =>
      rw [smul_lie]
      exact (bivectorSpan Q).smul_mem r h
  | smul_right r x y _ _ h =>
      rw [lie_smul]
      exact (bivectorSpan Q).smul_mem r h

/-- Native Lie-subalgebra packaging of the established linear-span closure. -/
def bivectorLieSubalgebra : LieSubalgebra ℝ (CliffordAlgebra Q) :=
  { bivectorSpan Q with
    lie_mem' := bivectorSpan_lie_mem Q }

/-- An internal phase from a positive orthonormal plane is noncentral:
it fails to commute with the first vector of that plane. -/
theorem orthonormal_phase_not_commute (u v : M)
    (hu : Q u = 1) (hv : Q v = 1)
    (huv : QuadraticMap.polar Q u v = 0) :
    ¬ Commute (ι Q u * ι Q v) (ι Q u) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hv_ne : ι Q v ≠ 0 := by
    intro hzero
    have hs := ι_sq_scalar Q v
    rw [hzero, hv, map_one, zero_mul] at hs
    exact zero_ne_one hs
  have haction : ⁅ι Q u * ι Q v, ι Q u⁆ = (-2 : ℝ) • ι Q v := by
    rw [product_commutator_vector, QuadraticMap.polar_comm Q v u, huv,
      QuadraticMap.polar_self, hu]
    norm_num
  intro hcomm
  have hz : (-2 : ℝ) • ι Q v = 0 := by
    rw [← haction, Ring.lie_def, hcomm.eq, sub_self]
  have hv_zero : ι Q v = 0 := by
    have h := congrArg (fun x : CliffordAlgebra Q => (-1 / 2 : ℝ) • x) hz
    norm_num [smul_smul] at h
    exact h
  exact hv_ne hv_zero

end Real

end InfoGeometry.Algebra.CliffordBivectorAction
