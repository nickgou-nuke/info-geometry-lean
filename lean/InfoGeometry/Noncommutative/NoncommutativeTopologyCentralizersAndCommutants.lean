/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure
public import InfoGeometry.Noncommutative.StarAlgebraPartialIsometriesAndPolar
public import Mathlib.Algebra.Ring.Center

@[expose] public section

/-!
# Noncommutative Topology of Commutants, Dense Centralizers, and Star-Loci

Building strictly on `TopologicalRingSpectrumAndClosure` and
`StarAlgebraPartialIsometriesAndPolar` without duplicating any existing definitions,
this module establishes deeper topological invariants of noncommutative centralizers:

1. **Topological Invariance of Commutants & Bicommutants (`[T2Space A]`)**:
   - `commutant_closure_eq : commutant (closure S) = commutant S`
   - `closure_subset_bicommutant : closure S ⊆ bicommutant S`
   - `bicommutant_closure_eq : bicommutant (closure S) = bicommutant S`
   - `closure_commutant_eq : closure (commutant S) = commutant S`
   - `isClosed_center : IsClosed (Subring.center A : Set A)`
   - **Dense Centralizer Theorem**: if `closure S = Set.univ`, then
     `commutant S = (Subring.center A : Set A)` (`commutant_eq_center_of_dense`),
     and a dense pairwise-commuting subset forces the whole ring `A` to be commutative.
2. **Structured Commutant Subring (`commutantSubring S`)**:
   - Package `commutant S` as a `Subring A`, with topological invariance under `closure`.
3. **Additional Noncommutative `*-Ring` Closed Loci (`[ContinuousStar A]`)**:
   - Closedness of skew-adjoint elements, normal elements, coisometries, partial isometries,
     and fixed-source/range equivalence sets (`{v | star v * v = p}`).
   - Star-invariance of `commutant S` for star-invariant sets `S`.
-/

namespace InfoGeometry.Noncommutative.NoncommutativeTopologyCentralizersAndCommutants

open InfoGeometry.Noncommutative.TopologicalRingSpectrumAndClosure
open InfoGeometry.Noncommutative.StarAlgebraPartialIsometriesAndPolar

section TopologicalCommutants

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

/-- In any Hausdorff topological ring, commuting with `S` is equivalent to commuting
with its topological closure `closure S`. -/
theorem commutant_closure_eq (S : Set A) :
    commutant (closure S) = commutant S := by
  refine Set.Subset.antisymm (commutant_antitone subset_closure) ?_
  intro x hx s hs
  have heq : { y : A | x * y = y * x } = commutant ({x} : Set A) := by
    ext y
    simp [commutant, eq_comm]
  have hclosed : IsClosed { y : A | x * y = y * x } :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hsub : S ⊆ { y : A | x * y = y * x } := fun t ht => hx t ht
  exact closure_minimal hsub hclosed hs

theorem closure_subset_bicommutant (S : Set A) :
    closure S ⊆ bicommutant S :=
  closure_minimal (subset_bicommutant S) (isClosed_bicommutant S)

theorem bicommutant_closure_eq (S : Set A) :
    bicommutant (closure S) = bicommutant S := by
  unfold bicommutant
  rw [commutant_closure_eq]

theorem closure_commutant_eq (S : Set A) :
    closure (commutant S) = commutant S :=
  (isClosed_commutant S).closure_eq

omit [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] in
theorem center_eq_commutant_univ :
    (Subring.center A : Set A) = commutant (Set.univ : Set A) := by
  ext x
  simp [Subring.mem_center_iff, commutant, eq_comm]

/-- The center `Subring.center A` is closed in any Hausdorff topological ring `A`. -/
theorem isClosed_center : IsClosed (Subring.center A : Set A) := by
  rw [center_eq_commutant_univ]
  exact isClosed_commutant Set.univ

/-- Any subset whose closure is the entire ring has commutant equal to the center. -/
theorem commutant_eq_center_of_dense {S : Set A} (hdense : closure S = Set.univ) :
    commutant S = (Subring.center A : Set A) := by
  rw [← commutant_closure_eq S, hdense, center_eq_commutant_univ]

/-- If a dense subset `S` has pairwise commuting elements, then the entire ring `A`
is commutative (`∀ x y : A, x * y = y * x`). -/
theorem mul_comm_of_dense_pairwise_comm {S : Set A} (hdense : closure S = Set.univ)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ x y : A, x * y = y * x := by
  have hsub : S ⊆ commutant S := fun x hx y hy => hcomm x hx y hy
  have huniv : commutant S = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    have hxcl : closure S ⊆ commutant S := closure_minimal hsub (isClosed_commutant S)
    rw [hdense] at hxcl
    exact hxcl trivial
  rw [commutant_eq_center_of_dense hdense] at huniv
  intro x y
  have hx : x ∈ (Subring.center A : Set A) := by rw [huniv]; trivial
  exact (Subring.mem_center_iff.mp hx y).symm

/-- Package `commutant S` as a `Subring A`. -/
def commutantSubring (S : Set A) : Subring A where
  carrier := commutant S
  zero_mem' := fun s _ => by rw [zero_mul, mul_zero]
  one_mem' := one_mem_commutant S
  add_mem' := add_mem_commutant
  neg_mem' := neg_mem_commutant
  mul_mem' := mul_mem_commutant

theorem isClosed_commutantSubring (S : Set A) :
    IsClosed (commutantSubring S : Set A) :=
  isClosed_commutant S

theorem commutantSubring_closure_eq (S : Set A) :
    commutantSubring (closure S) = commutantSubring S := by
  ext x
  exact Set.ext_iff.mp (commutant_closure_eq S) x

omit [T2Space A] in
theorem closure_ad_image_subset (a : A) (S : Set A) :
    (fun x : A => a * x - x * a) '' closure S ⊆
      closure ((fun x : A => a * x - x * a) '' S) :=
  image_closure_subset_closure_image
    ((continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const))

end TopologicalCommutants

section StarClosedLoci

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  [StarRing A] [ContinuousStar A]

omit [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [ContinuousStar A] in
theorem star_mem_commutant_of_starInvariant {S : Set A}
    (hS : ∀ s ∈ S, star s ∈ S) {x : A} (hx : x ∈ commutant S) :
    star x ∈ commutant S := by
  intro s hs
  calc
    star x * s = star x * star (star s) := by rw [star_star]
    _ = star (star s * x) := (star_mul _ _).symm
    _ = star (x * star s) := by rw [hx (star s) (hS s hs)]
    _ = star (star s) * star x := star_mul _ _
    _ = s * star x := by rw [star_star]

omit [IsTopologicalRing A] [T2Space A] in
theorem closure_starInvariant {S : Set A} (hS : ∀ x ∈ S, star x ∈ S)
    {x : A} (hx : x ∈ closure S) : star x ∈ closure S := by
  have hsub : star '' closure S ⊆ closure (star '' S) :=
    image_closure_subset_closure_image continuous_star
  refine closure_mono ?_ (hsub ⟨x, hx, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact hS z hz

theorem isClosed_skewAdjoint : IsClosed { x : A | star x = -x } :=
  isClosed_eq continuous_star continuous_neg

theorem isClosed_normal : IsClosed { x : A | star x * x = x * star x } :=
  isClosed_eq (continuous_star.mul continuous_id) (continuous_id.mul continuous_star)

theorem isClosed_coisometries : IsClosed { v : A | IsCoisometry v } :=
  isClosed_eq (continuous_id.mul continuous_star) continuous_const

theorem isClosed_partialIsometries : IsClosed { v : A | IsPartialIsometry v } :=
  isClosed_eq ((continuous_id.mul continuous_star).mul continuous_id) continuous_id

theorem isClosed_sourceEquiv (p : A) : IsClosed { v : A | star v * v = p } :=
  isClosed_eq (continuous_star.mul continuous_id) continuous_const

theorem isClosed_rangeEquiv (q : A) : IsClosed { v : A | v * star v = q } :=
  isClosed_eq (continuous_id.mul continuous_star) continuous_const

end StarClosedLoci

end InfoGeometry.Noncommutative.NoncommutativeTopologyCentralizersAndCommutants
