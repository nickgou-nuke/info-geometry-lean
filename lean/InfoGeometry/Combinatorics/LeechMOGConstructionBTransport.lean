/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechMOGCoordinateEquivalence

set_option autoImplicit false

/-!
# Construction-B numerator in MOG coordinates

This module transports the repository's existing mod-four/mod-eight
Construction-B numerator through the finite MOG-to-cyclic Golay coordinate
permutation proved in `LeechMOGCoordinateEquivalence.lean`. It preserves the
common residue parameter and the exact total-sum congruence.

The result is an equivalence of integer numerator predicates. It does not
identify the local Bmask span with CFSG's hexacode-defined code and does not
prove a real-scaled lattice isometry or a Leech classification theorem.
-/

namespace InfoGeometry.Combinatorics.LeechLattice.MOG

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice

/-- Reindex an integral numerator by the MOG coordinate permutation. -/
def permuteIntegerWord (a : IntegerWord24) : IntegerWord24 :=
  fun j => a (sigma j)

/-- Construction-B congruence carrier using the local MOG Bmask code and
MOG-labelled integer coordinates. The common residue and mod-eight sum
condition are retained verbatim. -/
def mogConstructionBNumerator : Set IntegerWord24 :=
  {a | ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ ∃ c : Word24, c ∈ mogGolayCode ∧
    (∀ i, a i ≡ m + 2 * wordLift c i [ZMOD 4]) ∧
    coordinateSum a ≡ 4 * m [ZMOD 8]}

theorem coordinateSum_permuteIntegerWord (a : IntegerWord24) :
    coordinateSum (permuteIntegerWord a) = coordinateSum a := by
  simp [coordinateSum, permuteIntegerWord, Equiv.sum_comp]

theorem constructionBNumerator_iff_mogConstructionBNumerator (a : IntegerWord24) :
    a ∈ InfoGeometry.Combinatorics.LeechLattice.constructionBNumerator ↔
      permuteIntegerWord a ∈ mogConstructionBNumerator := by
  constructor
  · rintro ⟨m, hm, c, hc, hcoord, hsum⟩
    have hcMap : c ∈ mogGolayCode.map permLin.toLinearMap := by
      rw [permLin_map_mogGolayCode, ← rootCode_eq_monsterGolayCode]
      exact hc
    rcases (Submodule.mem_map.mp hcMap) with ⟨d, hd, hcd⟩
    refine ⟨m, hm, d, hd, ?_, ?_⟩
    · intro j
      have h := hcoord (sigma j)
      rw [Int.modEq_iff_dvd] at h ⊢
      rcases h with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      rw [← hcd] at hz
      simpa [permLin, wordLift, permuteIntegerWord] using hz
    · rw [coordinateSum_permuteIntegerWord]
      exact hsum
  · rintro ⟨m, hm, d, hd, hcoord, hsum⟩
    have hdMap : permLin d ∈ monsterGolayCode := by
      rw [← permLin_map_mogGolayCode]
      exact Submodule.mem_map.mpr ⟨d, hd, rfl⟩
    have hc : permLin d ∈ codeSubmodule := by
      rwa [rootCode_eq_monsterGolayCode]
    refine ⟨m, hm, permLin d, hc, ?_, ?_⟩
    · intro i
      have h := hcoord (sigma.symm i)
      rw [Int.modEq_iff_dvd] at h ⊢
      rcases h with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hperm : permuteIntegerWord a (sigma.symm i) = a i := by
        simp [permuteIntegerWord]
      rw [hperm] at hz
      have hword : wordLift (permLin d) i = wordLift d (sigma.symm i) := by
        simp [permLin, wordLift]
      rw [hword]
      simpa using hz
    · have hsum' := coordinateSum_permuteIntegerWord a
      rw [← hsum']
      exact hsum

end InfoGeometry.Combinatorics.LeechLattice.MOG
