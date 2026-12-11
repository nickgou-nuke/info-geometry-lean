/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.LeechGolayCoordinateAction
import InfoGeometry.Combinatorics.LeechConstructionBIdentification

set_option autoImplicit false

/-! The exact pre-classification subgroup of coordinate symmetries preserving
the extended binary Golay code.  No identification with `M24` is asserted. -/
namespace InfoGeometry.Canonical.GolayPermutationSubgroup

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Canonical.LeechGolayCoordinateAction

def PreservesGolay (σ : Equiv.Perm (Fin 24)) : Prop :=
  ∀ c : Word24, c ∈ codeSubmodule ↔ permuteCoords σ c ∈ codeSubmodule

def golayPermutationSubgroup : Subgroup (Equiv.Perm (Fin 24)) where
  carrier := {σ | PreservesGolay σ}
  one_mem' := by intro c; simp [PreservesGolay]
  mul_mem' := by
    intro σ τ hσ hτ c
    change c ∈ codeSubmodule ↔ permuteCoords (σ * τ) c ∈ codeSubmodule
    rw [permuteCoords_comp]
    exact (hτ c).trans (hσ (permuteCoords τ c))
  inv_mem' := by
    intro σ hσ c
    have h := hσ (permuteCoords σ⁻¹ c)
    have hcancel : permuteCoords σ (permuteCoords σ⁻¹ c) = c := by
      rw [← permuteCoords_comp]
      simp
    rw [hcancel] at h
    exact h.symm

/-- The Golay-preserving subgroup acts on the real coordinate carrier by its
coordinate permutations. This supplies group-action data for a Klein-style view
of the carrier; it does not identify a named automorphism group. -/
instance golayPermutationSubgroupMulAction :
    MulAction golayPermutationSubgroup (Fin 24 → ℝ) where
  smul g x := permuteCoords g.1 x
  one_smul x := permuteCoords_id x
  mul_smul g h x := permuteCoords_comp g.1 h.1 x

def toCoordinateAutomorphism (g : golayPermutationSubgroup) :
    GolayCoordinateAutomorphism where
  perm := g.1
  code_mem_iff := g.2

theorem mapsTo_numerator (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onInteger numerator numerator :=
  (toCoordinateAutomorphism g).mapsTo_numerator

/-- Coordinate symmetries preserve the even numerator grade separately. -/
theorem mapsTo_evenBranch (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onInteger evenBranch evenBranch := by
  intro a ha
  rcases ha with ⟨c, hc, z, hz, rfl⟩
  refine ⟨permuteCoords g.1 c, (g.2 c).1 hc, permuteCoords g.1 z, ?_, ?_⟩
  · rw [coordinateSum_permute]
    exact hz
  · exact evenNumerator_permute g.1 c z

/-- Coordinate symmetries preserve the odd numerator grade separately. -/
theorem mapsTo_oddBranch (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onInteger oddBranch oddBranch := by
  intro a ha
  rcases ha with ⟨c, hc, z, hz, rfl⟩
  refine ⟨permuteCoords g.1 c, (g.2 c).1 hc, permuteCoords g.1 z, ?_, ?_⟩
  · rw [coordinateSum_permute]
    exact hz
  · exact oddNumerator_permute g.1 c z

/-- The same coordinate symmetry preserves the ordinary Construction-A
carrier, since reduction modulo two commutes with coordinate permutation and
the subgroup is defined by Golay-code preservation. -/
theorem mapsTo_constructionA (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onInteger
      InfoGeometry.Combinatorics.GolayConstructionA.lattice
      InfoGeometry.Combinatorics.GolayConstructionA.lattice := by
  intro a ha
  change reduceModTwo a ∈ codeSubmodule at ha
  change reduceModTwo (permuteCoords g.1 a) ∈ codeSubmodule
  have hcomm :
      reduceModTwo (permuteCoords g.1 a) =
        permuteCoords g.1 (reduceModTwo a) := by
    rfl
  rw [hcomm]
  exact (g.2 (reduceModTwo a)).1 ha

/-- The subgroup action is orthogonal on the ambient real 24-space. -/
theorem dotProduct_preserved
    (g : golayPermutationSubgroup) (x y : Fin 24 → ℝ) :
    dotProduct ((toCoordinateAutomorphism g).onReal x)
        ((toCoordinateAutomorphism g).onReal y) =
      dotProduct x y :=
  (toCoordinateAutomorphism g).dotProduct_onReal x y

/-- Hence every subgroup element preserves the Euclidean squared norm. -/
theorem normSq_preserved
    (g : golayPermutationSubgroup) (x : Fin 24 → ℝ) :
    dotProduct ((toCoordinateAutomorphism g).onReal x)
        ((toCoordinateAutomorphism g).onReal x) =
      dotProduct x x :=
  dotProduct_preserved g x x

/-- The action on the actual scaled Leech realization preserves squared norm. -/
theorem scaledLeechNorm_preserved
    (g : golayPermutationSubgroup) (a : Combinatorics.GolayConstructionA.IntegerWord24) :
    (∑ i, scaledRealization ((toCoordinateAutomorphism g).onInteger a) i *
        scaledRealization ((toCoordinateAutomorphism g).onInteger a) i) =
      ∑ i, scaledRealization a i * scaledRealization a i :=
  (toCoordinateAutomorphism g).scaled_normSq_preserved a

/-- Every Golay-preserving coordinate permutation maps the standard
Construction-B real carrier into itself. -/
theorem mapsTo_constructionBLeechLattice (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onReal constructionBLeechLattice
      constructionBLeechLattice := by
  intro x hx
  rcases hx with ⟨a, ha, rfl⟩
  have haNum : a ∈ numerator :=
    (numerator_iff_constructionBNumerator).2 ha
  have hmapNum :
      (toCoordinateAutomorphism g).onInteger a ∈ numerator :=
    (mapsTo_numerator g) haNum
  have hmapStandard :
      (toCoordinateAutomorphism g).onInteger a ∈ constructionBNumerator :=
    (numerator_iff_constructionBNumerator).1 hmapNum
  refine ⟨(toCoordinateAutomorphism g).onInteger a, hmapStandard, ?_⟩
  funext i
  change scaledRealization a ((toCoordinateAutomorphism g).perm.symm i) =
    scaledRealization ((toCoordinateAutomorphism g).onInteger a) i
  exact ((toCoordinateAutomorphism g).scaledRealization_onInteger a i).symm

/-- The Golay-preserving coordinate action carries the Construction-B carrier
onto itself, not merely into itself. The reverse inclusion is supplied by the
inverse coordinate permutation. -/
theorem image_constructionBLeechLattice (g : golayPermutationSubgroup) :
    (toCoordinateAutomorphism g).onReal '' constructionBLeechLattice =
      constructionBLeechLattice := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact mapsTo_constructionBLeechLattice g hy
  · intro x hx
    refine ⟨(toCoordinateAutomorphism g⁻¹).onReal x,
      mapsTo_constructionBLeechLattice g⁻¹ hx, ?_⟩
    change permuteCoords g.1 (permuteCoords (g⁻¹).1 x) = x
    rw [← permuteCoords_comp]
    simp

/-- The norm-four shell of the standard Construction-B carrier, expressed
using the ambient Euclidean inner product. -/
def constructionBNormFourShell : Set (Fin 24 → ℝ) :=
  {x | x ∈ constructionBLeechLattice ∧ dotProduct x x = 4}

/-- Every Golay-preserving coordinate permutation preserves the norm-four
shell, since it preserves both the carrier and the Euclidean quadratic form. -/
theorem mapsTo_constructionBNormFourShell (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onReal constructionBNormFourShell
      constructionBNormFourShell := by
  intro x hx
  refine ⟨mapsTo_constructionBLeechLattice g hx.1, ?_⟩
  change dotProduct ((toCoordinateAutomorphism g).onReal x)
      ((toCoordinateAutomorphism g).onReal x) = 4
  rw [normSq_preserved]
  exact hx.2

/-- In the Felix Klein sense, the Golay-preserving coordinate group has
exactly the same norm-four Leech shell as its invariant set. -/
theorem image_constructionBNormFourShell (g : golayPermutationSubgroup) :
    (toCoordinateAutomorphism g).onReal '' constructionBNormFourShell =
      constructionBNormFourShell := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact mapsTo_constructionBNormFourShell g hy
  · intro x hx
    refine ⟨(toCoordinateAutomorphism g⁻¹).onReal x,
      mapsTo_constructionBNormFourShell g⁻¹ hx, ?_⟩
    change permuteCoords g.1 (permuteCoords (g⁻¹).1 x) = x
    rw [← permuteCoords_comp]
    simp

/-- Summary of the subgroup's numerator and metric invariants. -/
theorem golay_permutation_subgroup_packet
    (g : golayPermutationSubgroup) :
    Set.MapsTo (toCoordinateAutomorphism g).onInteger numerator numerator ∧
    (∀ x y : Fin 24 → ℝ,
      dotProduct ((toCoordinateAutomorphism g).onReal x)
          ((toCoordinateAutomorphism g).onReal y) =
        dotProduct x y) := by
  exact ⟨mapsTo_numerator g, dotProduct_preserved g⟩

end InfoGeometry.Canonical.GolayPermutationSubgroup
