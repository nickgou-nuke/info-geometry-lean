/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.E8RootDecomposition
import InfoGeometry.Combinatorics.LeechEvenIntegral

/-!
# E₈ root norm gap against the constructed Leech numerator

This module compares the explicit rational-coordinate `E8Roots` carrier with the explicitly
constructed, scaled Golay numerator from `LeechEvenIntegral`. It proves that an injective,
zero-preserving map sending all E₈ roots into that numerator cannot preserve squared norms.
This is a finite-carrier obstruction only: it does not identify the numerator with the standard
Leech lattice, construct an `E₈³` lattice embedding, or prove a statement about `Λ₂₄`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.LeechE8NormGapBridge

open InfoGeometry.Canonical.E8RootDecomposition
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.GolayConstructionA

/-- A norm-two E₈ root cannot map to a nonzero vector of the constructed scaled numerator
while preserving squared norm: the target has squared norm at least four. -/
theorem e8Root_no_normPreserving_image
    (φ : (Fin 8 → ℚ) → IntegerWord24)
    (v : Fin 8 → ℚ) (hv : v ∈ E8Roots)
    (hmem : φ v ∈ numerator) (hne : φ v ≠ 0)
    (hiso : (e8NormSq v : ℝ) =
      ∑ i, scaledRealization (φ v) i * scaledRealization (φ v) i) :
    False := by
  have hroot : (e8NormSq v : ℝ) = 2 := by
    exact_mod_cast e8_roots_norm v hv
  have hmin := scaled_normSq_ge_four_of_ne_zero hmem hne
  rw [← hiso, hroot] at hmin
  norm_num at hmin

/-- There is no injective zero-preserving norm isometry from the explicit E₈ root carrier into
the nonzero points of the explicitly constructed scaled numerator. The hypotheses expose exactly
what an embedding must supply on this finite root carrier. -/
theorem no_injective_normPreserving_E8_root_embedding
    (φ : (Fin 8 → ℚ) → IntegerWord24)
    (hinj : Function.Injective φ) (hzero : φ 0 = 0)
    (hmem : ∀ v, v ∈ E8Roots → φ v ∈ numerator)
    (hiso : ∀ v, v ∈ E8Roots →
      (e8NormSq v : ℝ) =
        ∑ i, scaledRealization (φ v) i * scaledRealization (φ v) i) :
    False := by
  let v : Fin 8 → ℚ := fun i => if i = 0 ∨ i = 1 then 1 else 0
  have hvNorm : e8NormSq v = 2 := by
    simp [e8NormSq, e8Dot, v, Fin.sum_univ_succ]
    norm_num
  have hv : v ∈ E8Roots := by
    unfold E8Roots
    rw [Finset.mem_union]
    left
    unfold D8Roots
    rw [Finset.mem_filter]
    constructor
    · unfold D8Candidates
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i = 0 ∨ i = 1
      · simp [D8Base, v, hi]
      · simp [D8Base, v, hi]
    · exact hvNorm
  have hv0 : v ≠ 0 := by
    intro h
    have hval := congrArg (fun f : Fin 8 → ℚ => f 0) h
    norm_num [v] at hval
  have hφv : φ v ≠ 0 := by
    intro h
    apply hv0
    apply hinj
    calc
      φ v = 0 := h
      _ = φ 0 := hzero.symm
  exact e8Root_no_normPreserving_image φ v hv (hmem v hv) hφv (hiso v hv)

end InfoGeometry.Canonical.LeechE8NormGapBridge
