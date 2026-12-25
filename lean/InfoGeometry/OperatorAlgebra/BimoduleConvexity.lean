/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Star.Module
import Mathlib.Basic.Real.Star
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.NhdsWithin

/-!
# Convexity under independently normalized bimodule coefficients

The two actions are native module actions: `a • x` is the left `A` action,
and `MulOpposite.op b • x` is the right `B` action. A bimodule convex set is
closed under finite sums `∑ a i • (op (b i) • x i)` when the left row and
right column coefficients are independently normalized. The predicate uses only
the two specified actions; a genuine bimodule may additionally supply their
commutation instance. The elementary closure results do not require it.

These are algebraic closure properties, with ordinary real convexity proved
under explicit compatible real scalar towers, and topological closure proved
under continuous constant actions. No Hilbert-module or norm-ball theorem is
assumed in the definition.

The definition permits `Fin 0`. Therefore, empty-set convexity is not asserted
unconditionally when both coefficient rings may be trivial. The nonempty
zero-membership theorem uses a two-term disjoint-support witness and has no
characteristic restriction.

Reference: Kian--Dehghani, *A noncommutative convexity in C*-bimodules* (2017),
Definition 1, Remarks 5--6, Example 7, and Proposition 13.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra

open scoped BigOperators
open MulOpposite

section Bimodule

variable (A B : Type*) {E : Type*}
  [Ring A] [StarRing A] [Ring B] [StarRing B]
  [AddCommGroup E] [Module A E] [Module Bᵐᵒᵖ E]

/-- Closure under finite two-sided combinations with independent row and
column normalizations. The right action is the native opposite-ring action. -/
def IsBimoduleConvex (s : Set E) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A) (b : Fin n → B) (x : Fin n → E),
    (∑ i, a i * star (a i)) = 1 →
    (∑ i, star (b i) * b i) = 1 →
    (∀ i, x i ∈ s) →
    (∑ i, a i • (op (b i) • x i)) ∈ s

variable {A B}

namespace IsBimoduleConvex

variable {s t : Set E}

/-- One independently normalized coefficient on each side preserves the set. -/
theorem smul_op_smul_mem (hs : IsBimoduleConvex A B s)
    {a : A} {b : B} {x : E}
    (ha : a * star a = 1) (hb : star b * b = 1) (hx : x ∈ s) :
    a • (op b • x) ∈ s := by
  have h := hs 1 (fun _ => a) (fun _ => b) (fun _ => x)
    (by simpa only [Fin.sum_univ_one] using ha)
    (by simpa only [Fin.sum_univ_one] using hb) (fun _ => hx)
  simpa only [Fin.sum_univ_one] using h

/-- Left multiplication by a native unitary preserves a bimodule convex set. -/
theorem unitary_smul_mem (hs : IsBimoduleConvex A B s)
    (u : unitary A) {x : E} (hx : x ∈ s) : (u : A) • x ∈ s := by
  have h := hs.smul_op_smul_mem (a := (u : A)) (b := (1 : B))
    (Unitary.coe_mul_star_self u) (by simp) hx
  simpa only [op_one, one_smul] using h

/-- Right multiplication by a native unitary preserves a bimodule convex set. -/
theorem op_unitary_smul_mem (hs : IsBimoduleConvex A B s)
    (u : unitary B) {x : E} (hx : x ∈ s) : op (u : B) • x ∈ s := by
  have h := hs.smul_op_smul_mem (a := (1 : A)) (b := (u : B))
    (by simp) (Unitary.coe_star_mul_self u) hx
  simpa only [one_smul] using h

/-- In particular, bimodule convex sets are closed under negation. -/
theorem neg_mem (hs : IsBimoduleConvex A B s) {x : E} (hx : x ∈ s) :
    -x ∈ s := by
  have h := hs.smul_op_smul_mem (a := (-1 : A)) (b := (1 : B))
    (by simp) (by simp) hx
  simpa only [op_one, one_smul, neg_one_smul] using h

/-- Disjoint two-term coefficient supports force every nonempty bimodule
convex set to contain zero. This argument works in every characteristic. -/
theorem zero_mem (hs : IsBimoduleConvex A B s) (hne : s.Nonempty) : (0 : E) ∈ s := by
  rcases hne with ⟨x, hx⟩
  have h := hs 2
    (fun i => if i = 0 then (0 : A) else 1)
    (fun i => if i = 0 then (1 : B) else 0)
    (fun _ => x)
    (by simp [Fin.sum_univ_two])
    (by simp) (fun _ => hx)
  simpa [Fin.sum_univ_two] using h

theorem univ : IsBimoduleConvex A B (Set.univ : Set E) := by
  intro n a b x _ _ _
  exact Set.mem_univ _

theorem inter (hs : IsBimoduleConvex A B s) (ht : IsBimoduleConvex A B t) :
    IsBimoduleConvex A B (s ∩ t) := by
  intro n a b x ha hb hx
  exact ⟨hs n a b x ha hb (fun i => (hx i).1),
    ht n a b x ha hb (fun i => (hx i).2)⟩

theorem iInter {ι : Sort*} (s : ι → Set E)
    (hs : ∀ i, IsBimoduleConvex A B (s i)) :
    IsBimoduleConvex A B (⋂ i, s i) := by
  intro n a b x ha hb hx
  refine Set.mem_iInter.mpr fun j => ?_
  exact hs j n a b x ha hb (fun i => Set.mem_iInter.mp (hx i) j)

/-- The zero singleton is closed under every normalized combination. -/
theorem singleton_zero : IsBimoduleConvex A B ({0} : Set E) := by
  intro n a b x _ _ hx
  have hx0 : ∀ i, x i = 0 := fun i => Set.mem_singleton_iff.mp (hx i)
  simp only [Set.mem_singleton_iff, hx0, smul_zero, Finset.sum_const_zero]

/-- A singleton has bimodule convexity exactly when its point is zero. -/
theorem singleton_iff {x : E} :
    IsBimoduleConvex A B ({x} : Set E) ↔ x = 0 := by
  constructor
  · intro hs
    have h0 := hs.zero_mem ⟨x, Set.mem_singleton x⟩
    exact (Set.mem_singleton_iff.mp h0).symm
  · rintro rfl
    exact singleton_zero

theorem not_singleton {x : E} (hx : x ≠ 0) :
    ¬ IsBimoduleConvex A B ({x} : Set E) :=
  fun hs => hx (singleton_iff.mp hs)

section RealConvexity

variable [Algebra ℝ A] [Algebra ℝ B]
  [StarModule ℝ A] [StarModule ℝ B]
  [Module ℝ E] [IsScalarTower ℝ A E] [IsScalarTower ℝ Bᵐᵒᵖ E]

/-- Ordinary real convexity follows by using square roots of scalar weights
as both independently normalized coefficient families. -/
theorem convex (hs : IsBimoduleConvex A B s) : Convex ℝ s := by
  intro x hx y hy r t hr ht hrt
  let a : Fin 2 → A := fun i =>
    if i = 0 then Real.sqrt r • (1 : A) else Real.sqrt t • (1 : A)
  let b : Fin 2 → B := fun i =>
    if i = 0 then Real.sqrt r • (1 : B) else Real.sqrt t • (1 : B)
  let z : Fin 2 → E := fun i => if i = 0 then x else y
  have hrr : Real.sqrt r * Real.sqrt r = r := by
    simpa only [pow_two] using Real.sq_sqrt hr
  have htt : Real.sqrt t * Real.sqrt t = t := by
    simpa only [pow_two] using Real.sq_sqrt ht
  have ha : (∑ i, a i * star (a i)) = 1 := by
    rw [Fin.sum_univ_two]
    change (Real.sqrt r • (1 : A)) * star (Real.sqrt r • (1 : A)) +
      (Real.sqrt t • (1 : A)) * star (Real.sqrt t • (1 : A)) = 1
    simp only [star_smul, star_trivial, star_one, smul_mul_assoc, one_mul,
      smul_smul, hrr, htt, ← add_smul, hrt, one_smul]
  have hb : (∑ i, star (b i) * b i) = 1 := by
    rw [Fin.sum_univ_two]
    change star (Real.sqrt r • (1 : B)) * (Real.sqrt r • (1 : B)) +
      star (Real.sqrt t • (1 : B)) * (Real.sqrt t • (1 : B)) = 1
    simp only [star_smul, star_trivial, star_one, smul_mul_assoc, one_mul,
      smul_smul, hrr, htt, ← add_smul, hrt, one_smul]
  have hz : ∀ i, z i ∈ s := by
    intro i
    by_cases hi : i = 0
    · simpa only [z, ite_eq_left hi] using hx
    · simpa only [z, ite_eq_right hi] using hy
  have h := hs 2 a b z ha hb hz
  rw [Fin.sum_univ_two] at h
  change (Real.sqrt r • (1 : A)) • ((Real.sqrt r • (1 : Bᵐᵒᵖ)) • x) +
    (Real.sqrt t • (1 : A)) • ((Real.sqrt t • (1 : Bᵐᵒᵖ)) • y) ∈ s at h
  simpa only [smul_one_smul A, smul_one_smul Bᵐᵒᵖ, smul_smul, hrr, htt] using h

end RealConvexity

section Topology

variable [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousConstSMul A E] [ContinuousConstSMul Bᵐᵒᵖ E]

/-- Closure preserves bimodule convexity whenever the two constant actions
are continuous. This applies to each of the paper's compatible norm topologies. -/
theorem closure (hs : IsBimoduleConvex A B s) :
    IsBimoduleConvex A B (_root_.closure s) := by
  intro n a b x ha hb hx
  let F : (Fin n → E) → E := fun y => ∑ i, a i • (op (b i) • y i)
  have hcont : Continuous F := by
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).const_smul (op (b i))).const_smul (a i)
  have hmaps : Set.MapsTo F (Set.pi Set.univ (fun _ : Fin n => s)) s := by
    intro y hy
    exact hs n a b y ha hb (fun i => hy i (Set.mem_univ i))
  have hxprod : x ∈ _root_.closure (Set.pi Set.univ (fun _ : Fin n => s)) :=
    mem_closure_pi.mpr fun i _ => hx i
  exact (hmaps.closure hcont) hxprod

end Topology

end IsBimoduleConvex

end Bimodule

section Regular

variable {A : Type*} [Ring A] [StarRing A]

/-- The adjoint-paired specialization on a regular star-ring bimodule. -/
def IsCStarConvex (s : Set A) : Prop :=
  ∀ (n : ℕ) (c : Fin n → A) (x : Fin n → A),
    (∑ i, star (c i) * c i) = 1 →
    (∀ i, x i ∈ s) →
    (∑ i, star (c i) * x i * c i) ∈ s

/-- Independent two-sided convexity implies the usual adjoint-paired
C*-convexity on the regular bimodule. -/
theorem IsBimoduleConvex.isCStarConvex {s : Set A}
    (hs : IsBimoduleConvex A A s) : IsCStarConvex s := by
  intro n c x hc hx
  have h := hs n (fun i => star (c i)) c x
    (by simpa only [star_star] using hc) hc hx
  simpa only [op_smul_eq_mul, smul_eq_mul, mul_assoc] using h

/-- The unit singleton is C*-convex even though independent coefficient
families need not preserve it. -/
theorem isCStarConvex_singleton_one : IsCStarConvex ({1} : Set A) := by
  intro n c x hc hx
  have hx1 : ∀ i, x i = 1 := fun i => Set.mem_singleton_iff.mp (hx i)
  simpa only [Set.mem_singleton_iff, hx1, mul_one] using hc

/-- The nonzero unit singleton separates C*-convexity from the independent
two-sided closure property in every nontrivial star ring. -/
theorem not_isBimoduleConvex_singleton_one [Nontrivial A] :
    ¬ IsBimoduleConvex A A ({1} : Set A) :=
  IsBimoduleConvex.not_singleton (A := A) (B := A) one_ne_zero

end Regular

end InfoGeometry.OperatorAlgebra
