/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
import InfoGeometry.Lie.CanonicalZornCartanAdjointRootBrackets
import InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge
import InfoGeometry.Lie.CanonicalZornIsKilling
import InfoGeometry.Lie.SplitOctonionAxialCartanFlow
import InfoGeometry.Algebra.Zorn.SplitOctonionDerivationConjugation
import InfoGeometry.Canonical.Barbaresco2020Souriau
import InfoGeometry.Orthogonal.O55ContactFiveGrading
import InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra
import InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.DirectSum.Internal

/-!
# Contact 5-Grading of $\mathfrak{g}_{2(2)} = \operatorname{Der}(\mathbb{O}')$, $\mathfrak{g}_0 \cong \mathfrak{so}(2,1) \oplus \mathbb{R}$, and Horizon Nilpotency

This module formalizes the canonical contact/Heisenberg parabolic 5-grading
$$1 + 4 + 4 + 4 + 1 = 14$$
of the 14-dimensional split real Lie algebra $\mathfrak{g}_{2(2)} = \operatorname{Der}(\mathbb{O}')$
(`CanonicalZornDerivation.canonicalZornDerivations`) induced by the contact Euler element
`contactEulerElement = -rootDerivation 6 + rootDerivation 13`:

1. **Exact 5-grading decomposition**: `g22GradeSubmodule k` for `k ∈ {-2, -1, 0, 1, 2}` has
   explicit root-vector bases, dimensions `1 + 4 + 4 + 4 + 1 = 14`, Lie bracket grading
   `⁅X, Y⁆ ∈ g22GradeSubmodule (i + j)`, and internal direct sum `DirectSum.IsInternal`.
2. **Heisenberg nilradicals & horizon center**: `heisenbergPlus` (dim 5) and `heisenbergMinus` (dim 5)
   with nondegenerate symplectic brackets landing in the 1D center `g22GradeSubmodule 2 = span {rootDerivation 12}`
   and index-2 operator nilpotency `(rootDerivation 12 : EndCZ)^2 = 0`.
3. **Grade-0 isomorphism**: `g22GradeZeroSubalgebra ≃ₗ⁅ℝ⁆ (SO21 × ℝ)` with explicit $\mathfrak{sl}(2,\mathbb{R})$
   triple `(sl2H, sl2E, sl2F)` and central Euler generator.
4. **Euler invariance, Kantor–Tanaka quintic identity & Killing orthogonality**:
   `adZ^5 - 5 adZ^3 + 4 adZ = 0`, finite Euler flow preservation of every grade space, and
   `trace(ad X ∘ₗ ad Y) = 0` for `i + j ≠ 0`.
5. **Cross-module bridges**: alignment with `O55ContactFiveGrading`, `FiveGradedLieSuperalgebra`,
   and `SplitOctonionDoubleKreinSheetBridge`.
-/

noncomputable section

namespace InfoGeometry.Lie.G22StabilizerHorizonBridge

open scoped BigOperators Matrix
open InfoGeometry.Canonical
open InfoGeometry.Canonical.ZornMatrix
open InfoGeometry.Algebra.ZornVectorMatrix hiding add_smul add_zero smul_add smul_zero sub_self zero_add
open InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge
open InfoGeometry.Algebra.Zorn.G2ZornDerivationRootRepresentation
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationDimension
open InfoGeometry.Lie.CanonicalZornDerivationExponential
open InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge
open InfoGeometry.Lie.CanonicalZornCartanAdjointAction
open InfoGeometry.Lie.CanonicalZornCartanAdjointSpectrum
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
open InfoGeometry.Lie.SplitOctonionAxialCartanDerivation
open InfoGeometry.Lie.SplitOctonionAxialCartanFlow
open InfoGeometry.Lie.SplitOctonionAxialCartanErlangen

abbrev Der := CanonicalZornCartanAdjointRootDecomposition.Der
abbrev CZ := InfoGeometry.Canonical.ZornMatrix ℝ
abbrev EndCZ := InfoGeometry.Lie.CanonicalZornDerivation.EndCZ

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Section 1: Contact Euler Element and 5-Grading (`1 + 4 + 4 + 4 + 1 = 14`) -/

/-- The traceless Cartan weight `k = (0, 1, -1)` defining the contact Euler grading element. -/
def contactEulerWeight : TracelessWeight :=
  ⟨![0, 1, -1], by
    change ∑ i : Fin 3, (![0, 1, -1] : Fin 3 → ℝ) i = 0
    simp [Fin.sum_univ_three]⟩

@[simp] theorem contactEulerWeight_apply (i : Fin 3) :
    contactEulerWeight.1 i = (![0, 1, -1] : Fin 3 → ℝ) i := rfl

/-- The contact Euler element in `Der = canonicalZornDerivations`. -/
def contactEulerElement : Der :=
  axialCartanLieEquiv contactEulerWeight

/-- Explicit expansion of `contactEulerElement` in the 14D root-derivation basis:
`contactEulerElement = -rootDerivation 6 + rootDerivation 13`. -/
theorem contactEulerElement_eq :
    contactEulerElement = -rootDerivation 6 + rootDerivation 13 := by
  apply canonicalParameterLinearEquiv.symm.injective
  rw [map_add, map_neg]
  change parameterLinearEquiv.symm (vectorCanonicalLinearEquiv.symm
      (axialCartanDerivationLinear contactEulerWeight)) =
    -(canonicalParameterLinearEquiv.symm (canonicalParameterLinearEquiv (parameterUnit 6))) +
      canonicalParameterLinearEquiv.symm (canonicalParameterLinearEquiv (parameterUnit 13))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  funext j
  fin_cases j <;>
    simp [parameterLinearEquiv, vectorCanonicalLinearEquiv, canonicalToVectorDerivation,
      derivationParameters, axialCartanDerivationLinear, axialCartanDerivation,
      axialCartanEnd, contactEulerWeight, canonicalVectorEquiv,
      InfoGeometry.Algebra.ZornVectorMatrix.E22,
      InfoGeometry.Algebra.ZornVectorMatrix.U,
      InfoGeometry.Algebra.ZornVectorMatrix.V,
      InfoGeometry.Algebra.ZornVec3.basis,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit]

/-- Integer contact grade assigned to each of the 14 canonical basis derivations. -/
def contactGradeIndex (j : Fin 14) : ℤ :=
  match j with
  | 0 => 0
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 4 => -1
  | 5 => -1
  | 6 => 0
  | 7 => -2
  | 8 => 1
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 2
  | 13 => 0

theorem rootWeight_contactEulerWeight (j : Fin 14) :
    rootWeight j contactEulerWeight = (contactGradeIndex j : ℝ) := by
  fin_cases j <;>
    simp [rootWeight, coordWeight, contactEulerWeight, contactGradeIndex] <;>
    norm_num

/-- Every canonical basis derivation `rootDerivation j` is an eigenvector of `ad(contactEulerElement)`
with integer eigenvalue `contactGradeIndex j ∈ {-2, -1, 0, 1, 2}`. -/
theorem ad_contactEulerElement_rootDerivation (j : Fin 14) :
    ⁅contactEulerElement, rootDerivation j⁆ =
      (contactGradeIndex j : ℝ) • rootDerivation j := by
  have h := adCartan_rootDerivation contactEulerWeight j
  rw [adCartan_apply] at h
  change ⁅contactEulerElement, rootDerivation j⁆ =
    (rootWeight j contactEulerWeight) • rootDerivation j at h
  rw [h, rootWeight_contactEulerWeight]

/-- The `k`-th contact grade submodule of `Der = canonicalZornDerivations`. -/
def g22GradeSubmodule (k : ℤ) : Submodule ℝ Der where
  carrier := {D | ⁅contactEulerElement, D⁆ = (k : ℝ) • D}
  zero_mem' := by simp
  add_mem' := by
    intro D E hD hE
    change ⁅contactEulerElement, D + E⁆ = (k : ℝ) • (D + E)
    rw [lie_add, hD, hE, smul_add]
  smul_mem' := by
    intro r D hD
    change ⁅contactEulerElement, r • D⁆ = (k : ℝ) • (r • D)
    rw [lie_smul, hD, smul_comm]

@[simp] theorem mem_g22GradeSubmodule_iff (k : ℤ) (D : Der) :
    D ∈ g22GradeSubmodule k ↔ ⁅contactEulerElement, D⁆ = (k : ℝ) • D := Iff.rfl

theorem rootDerivation_mem_g22GradeSubmodule (j : Fin 14) :
    rootDerivation j ∈ g22GradeSubmodule (contactGradeIndex j) :=
  ad_contactEulerElement_rootDerivation j

/-- Coordinate characterization of `g22GradeSubmodule k`: `D` lies in grade `k` if and only if
every parameter coordinate with `contactGradeIndex j ≠ k` vanishes. -/
theorem mem_g22GradeSubmodule_iff_coord_zero (k : ℤ) (D : Der) :
    D ∈ g22GradeSubmodule k ↔
      ∀ j : Fin 14, contactGradeIndex j ≠ k →
        (canonicalParameterLinearEquiv.symm D) j = 0 := by
  let p : Params := canonicalParameterLinearEquiv.symm D
  have hD : D = canonicalParameterLinearEquiv p :=
    (canonicalParameterLinearEquiv.apply_symm_apply D).symm
  constructor
  · intro hmem j hj
    have had : adCartanCoordinates contactEulerWeight p = (k : ℝ) • p := by
      have ht := congrArg (fun X : Der => canonicalParameterLinearEquiv.symm X) hmem
      change canonicalParameterLinearEquiv.symm ⁅contactEulerElement, D⁆ =
        canonicalParameterLinearEquiv.symm ((k : ℝ) • D) at ht
      rw [map_smul] at ht
      simpa [p, adCartanCoordinates, adCartan_apply, contactEulerElement] using ht
    have hcomp := congrFun had j
    rw [adCartanCoordinates_apply_diagonal] at hcomp
    have hdiag : adCartanDiagonalCoefficient contactEulerWeight j = (contactGradeIndex j : ℝ) := by
      rw [← rootWeight_eq_adCartanDiagonalCoefficient, rootWeight_contactEulerWeight]
    rw [hdiag] at hcomp
    have hmul : ((contactGradeIndex j : ℝ) - (k : ℝ)) * p j = 0 := by
      have : (contactGradeIndex j : ℝ) * p j = (k : ℝ) * p j := by
        simpa [smul_eq_mul] using hcomp
      linarith
    have hne : (contactGradeIndex j : ℝ) - (k : ℝ) ≠ 0 := by
      intro h0
      apply hj
      exact Int.cast_injective (sub_eq_zero.mp h0)
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · intro hzero
    rw [mem_g22GradeSubmodule_iff]
    apply canonicalParameterLinearEquiv.symm.injective
    rw [map_smul]
    have hlhs : canonicalParameterLinearEquiv.symm ⁅contactEulerElement, D⁆ =
        adCartanCoordinates contactEulerWeight p := by
      simp [p, adCartanCoordinates, adCartan_apply, contactEulerElement]
    rw [hlhs]
    funext j
    rw [adCartanCoordinates_apply_diagonal]
    have hdiag : adCartanDiagonalCoefficient contactEulerWeight j = (contactGradeIndex j : ℝ) := by
      rw [← rootWeight_eq_adCartanDiagonalCoefficient, rootWeight_contactEulerWeight]
    rw [hdiag]
    by_cases hjk : contactGradeIndex j = k
    · subst hjk
      simp [p, smul_eq_mul]
    · simp [p, hzero j hjk, smul_eq_mul]

private theorem rootDerivation_decomp (D : Der) :
    D = ∑ j : Fin 14, (canonicalParameterLinearEquiv.symm D) j • rootDerivation j := by
  let p := canonicalParameterLinearEquiv.symm D
  have hp : p = ∑ j : Fin 14, p j • parameterUnit j := by
    funext i
    simp [parameterUnit]
  calc
    D = canonicalParameterLinearEquiv p := (canonicalParameterLinearEquiv.apply_symm_apply D).symm
    _ = canonicalParameterLinearEquiv (∑ j : Fin 14, p j • parameterUnit j) :=
      congrArg canonicalParameterLinearEquiv hp
    _ = ∑ j : Fin 14, p j • rootDerivation j := by
      simp [rootDerivation, map_sum, map_smul]

/-- Explicit 1D basis span for grade `-2`. -/
theorem g22GradeSubmodule_neg_two_eq_span :
    g22GradeSubmodule (-2) = Submodule.span ℝ ({rootDerivation 7} : Set Der) := by
  apply le_antisymm
  · intro D hD
    have hzero := (mem_g22GradeSubmodule_iff_coord_zero (-2) D).mp hD
    have hdecomp := rootDerivation_decomp D
    have h7 : D = (canonicalParameterLinearEquiv.symm D) 7 • rootDerivation 7 := by
      conv_lhs => rw [hdecomp]
      apply Finset.sum_eq_single (7 : Fin 14)
      · intro j _ hj7
        rw [hzero j (by fin_cases j <;> first | exact (hj7 rfl).elim | simp [contactGradeIndex])]
        exact zero_smul ℝ _
      · intro h; exact absurd (Finset.mem_univ (7 : Fin 14)) h
    rw [h7]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.2
    intro D hD
    simp only [Set.mem_singleton_iff] at hD
    subst hD
    exact rootDerivation_mem_g22GradeSubmodule 7

theorem g22GradeSubmodule_neg_two_finrank :
    Module.finrank ℝ (g22GradeSubmodule (-2)) = 1 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  rw [g22GradeSubmodule_neg_two_eq_span]
  exact finrank_span_singleton (rootDerivation_ne_zero 7)

/-- Explicit 4D basis span for grade `-1`. -/
theorem g22GradeSubmodule_neg_one_eq_span :
    g22GradeSubmodule (-1) =
      Submodule.span ℝ ({rootDerivation 2, rootDerivation 3, rootDerivation 4, rootDerivation 5} : Set Der) := by
  apply le_antisymm
  · intro D hD
    have hzero := (mem_g22GradeSubmodule_iff_coord_zero (-1) D).mp hD
    rw [rootDerivation_decomp D]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : contactGradeIndex j = -1
    · fin_cases j <;> simp [contactGradeIndex] at hj <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hzero j hj, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.2
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact rootDerivation_mem_g22GradeSubmodule 2
    · exact rootDerivation_mem_g22GradeSubmodule 3
    · exact rootDerivation_mem_g22GradeSubmodule 4
    · exact rootDerivation_mem_g22GradeSubmodule 5

theorem g22GradeSubmodule_neg_one_finrank :
    Module.finrank ℝ (g22GradeSubmodule (-1)) = 4 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  let idx : Fin 4 → Fin 14 := ![2, 3, 4, 5]
  have hinj : Function.Injective idx := by decide
  have hLI : LinearIndependent ℝ (fun i : Fin 4 => rootDerivation (idx i)) := by
    simpa [Function.comp_def, rootDerivationBasis_apply] using
      rootDerivationBasis.linearIndependent.comp idx hinj
  have hrange : Set.range (fun i : Fin 4 => rootDerivation (idx i)) =
      ({rootDerivation 2, rootDerivation 3, rootDerivation 4, rootDerivation 5} : Set Der) := by
    ext D
    simp [idx, Fin.exists_fin_succ, eq_comm]
  rw [g22GradeSubmodule_neg_one_eq_span, ← hrange, finrank_span_eq_card hLI, Fintype.card_fin]

/-- Explicit 4D basis span for grade `0`. -/
theorem g22GradeSubmodule_zero_eq_span :
    g22GradeSubmodule 0 =
      Submodule.span ℝ ({rootDerivation 0, rootDerivation 6, rootDerivation 10, rootDerivation 13} : Set Der) := by
  apply le_antisymm
  · intro D hD
    have hzero := (mem_g22GradeSubmodule_iff_coord_zero 0 D).mp hD
    rw [rootDerivation_decomp D]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : contactGradeIndex j = 0
    · fin_cases j <;> simp [contactGradeIndex] at hj <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hzero j hj, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.2
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact rootDerivation_mem_g22GradeSubmodule 0
    · exact rootDerivation_mem_g22GradeSubmodule 6
    · exact rootDerivation_mem_g22GradeSubmodule 10
    · exact rootDerivation_mem_g22GradeSubmodule 13

theorem g22GradeSubmodule_zero_finrank :
    Module.finrank ℝ (g22GradeSubmodule 0) = 4 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  let idx : Fin 4 → Fin 14 := ![0, 6, 10, 13]
  have hinj : Function.Injective idx := by decide
  have hLI : LinearIndependent ℝ (fun i : Fin 4 => rootDerivation (idx i)) := by
    simpa [Function.comp_def, rootDerivationBasis_apply] using
      rootDerivationBasis.linearIndependent.comp idx hinj
  have hrange : Set.range (fun i : Fin 4 => rootDerivation (idx i)) =
      ({rootDerivation 0, rootDerivation 6, rootDerivation 10, rootDerivation 13} : Set Der) := by
    ext D
    simp [idx, Fin.exists_fin_succ, eq_comm]
  rw [g22GradeSubmodule_zero_eq_span, ← hrange, finrank_span_eq_card hLI, Fintype.card_fin]

/-- Explicit 4D basis span for grade `1`. -/
theorem g22GradeSubmodule_one_eq_span :
    g22GradeSubmodule 1 =
      Submodule.span ℝ ({rootDerivation 1, rootDerivation 8, rootDerivation 9, rootDerivation 11} : Set Der) := by
  apply le_antisymm
  · intro D hD
    have hzero := (mem_g22GradeSubmodule_iff_coord_zero 1 D).mp hD
    rw [rootDerivation_decomp D]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : contactGradeIndex j = 1
    · fin_cases j <;> simp [contactGradeIndex] at hj <;>
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [hzero j hj, zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.2
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact rootDerivation_mem_g22GradeSubmodule 1
    · exact rootDerivation_mem_g22GradeSubmodule 8
    · exact rootDerivation_mem_g22GradeSubmodule 9
    · exact rootDerivation_mem_g22GradeSubmodule 11

theorem g22GradeSubmodule_one_finrank :
    Module.finrank ℝ (g22GradeSubmodule 1) = 4 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  let idx : Fin 4 → Fin 14 := ![1, 8, 9, 11]
  have hinj : Function.Injective idx := by decide
  have hLI : LinearIndependent ℝ (fun i : Fin 4 => rootDerivation (idx i)) := by
    simpa [Function.comp_def, rootDerivationBasis_apply] using
      rootDerivationBasis.linearIndependent.comp idx hinj
  have hrange : Set.range (fun i : Fin 4 => rootDerivation (idx i)) =
      ({rootDerivation 1, rootDerivation 8, rootDerivation 9, rootDerivation 11} : Set Der) := by
    ext D
    simp [idx, Fin.exists_fin_succ, eq_comm]
  rw [g22GradeSubmodule_one_eq_span, ← hrange, finrank_span_eq_card hLI, Fintype.card_fin]

/-- Explicit 1D basis span for grade `2`. -/
theorem g22GradeSubmodule_two_eq_span :
    g22GradeSubmodule 2 = Submodule.span ℝ ({rootDerivation 12} : Set Der) := by
  apply le_antisymm
  · intro D hD
    have hzero := (mem_g22GradeSubmodule_iff_coord_zero 2 D).mp hD
    have hdecomp := rootDerivation_decomp D
    have h12 : D = (canonicalParameterLinearEquiv.symm D) 12 • rootDerivation 12 := by
      conv_lhs => rw [hdecomp]
      apply Finset.sum_eq_single (12 : Fin 14)
      · intro j _ hj12
        rw [hzero j (by fin_cases j <;> first | exact (hj12 rfl).elim | simp [contactGradeIndex])]
        exact zero_smul ℝ _
      · intro h; exact absurd (Finset.mem_univ (12 : Fin 14)) h
    rw [h12]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.2
    intro D hD
    simp only [Set.mem_singleton_iff] at hD
    subst hD
    exact rootDerivation_mem_g22GradeSubmodule 12

theorem g22GradeSubmodule_two_finrank :
    Module.finrank ℝ (g22GradeSubmodule 2) = 1 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  rw [g22GradeSubmodule_two_eq_span]
  exact finrank_span_singleton (rootDerivation_ne_zero 12)

/-- Outside `{-2, -1, 0, 1, 2}`, every grade space is `⊥`. -/
theorem g22GradeSubmodule_eq_bot_of_not_mem (k : ℤ)
    (hk : k ∉ ({-2, -1, 0, 1, 2} : Finset ℤ)) :
    g22GradeSubmodule k = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  have hzero := (mem_g22GradeSubmodule_iff_coord_zero k D).mp hD
  have hp0 : canonicalParameterLinearEquiv.symm D = 0 := by
    funext j
    apply hzero j
    intro hjk
    apply hk
    rw [← hjk]
    fin_cases j <;> simp [contactGradeIndex]
  exact (canonicalParameterLinearEquiv.symm).injective (by simpa using hp0)

/-- The contact 5-grading dimensions satisfy `1 + 4 + 4 + 4 + 1 = 14 = finrank ℝ Der`. -/
theorem g22GradeSubmodule_finrank_sum :
    Module.finrank ℝ (g22GradeSubmodule (-2)) +
      Module.finrank ℝ (g22GradeSubmodule (-1)) +
      Module.finrank ℝ (g22GradeSubmodule 0) +
      Module.finrank ℝ (g22GradeSubmodule 1) +
      Module.finrank ℝ (g22GradeSubmodule 2) = 14 ∧
    Module.finrank ℝ Der = 14 := by
  rw [g22GradeSubmodule_neg_two_finrank, g22GradeSubmodule_neg_one_finrank,
    g22GradeSubmodule_zero_finrank, g22GradeSubmodule_one_finrank,
    g22GradeSubmodule_two_finrank, finrank_canonicalZornDerivations]
  exact ⟨by norm_num, rfl⟩

/-- The five grade spaces span all of `Der = canonicalZornDerivations`. -/
theorem g22GradeSubmodule_iSup_eq_top :
    (⨆ k ∈ ({-2, -1, 0, 1, 2} : Finset ℤ), g22GradeSubmodule k) = ⊤ := by
  apply top_unique
  rw [← rootDerivationBasis_span]
  apply Submodule.span_le.2
  intro D hD
  obtain ⟨j, rfl⟩ := hD
  rw [rootDerivationBasis_apply]
  refine Submodule.mem_iSup_of_mem (contactGradeIndex j) ?_
  refine Submodule.mem_iSup_of_mem (by fin_cases j <;> simp [contactGradeIndex]) ?_
  exact rootDerivation_mem_g22GradeSubmodule j

/-- All `ℤ`-indexed grade spaces span `Der`. -/
theorem g22GradeSubmodule_iSup_int_eq_top :
    (⨆ k : ℤ, g22GradeSubmodule k) = ⊤ := by
  apply top_unique
  rw [← g22GradeSubmodule_iSup_eq_top]
  refine iSup₂_le fun k _ => le_iSup g22GradeSubmodule k

/-- Distinct contact grade spaces are disjoint. -/
theorem g22GradeSubmodule_pairwise_disjoint :
    Pairwise (fun i j : ℤ => Disjoint (g22GradeSubmodule i) (g22GradeSubmodule j)) := by
  intro i j hij
  rw [Submodule.disjoint_def]
  intro D hDi hDj
  have h1 : ⁅contactEulerElement, D⁆ = (i : ℝ) • D := hDi
  have h2 : ⁅contactEulerElement, D⁆ = (j : ℝ) • D := hDj
  have hsub : ((i : ℝ) - (j : ℝ)) • D = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have hne : (i : ℝ) - (j : ℝ) ≠ 0 := by
    intro h0
    exact hij (Int.cast_injective (sub_eq_zero.mp h0))
  exact (smul_eq_zero.mp hsub).resolve_left hne

/-- The `ℤ`-indexed contact grade submodules are `iSupIndep`. -/
theorem g22GradeSubmodule_iSupIndep :
    iSupIndep g22GradeSubmodule := by
  intro k
  rw [Submodule.disjoint_def]
  intro D hDk hDne
  have hcoord : ∀ j : Fin 14, (canonicalParameterLinearEquiv.symm D) j = 0 := by
    intro j
    by_cases hjk : contactGradeIndex j = k
    · -- Since `D ∈ ⨆ i ≠ k, g22GradeSubmodule i`, the `j`-th coordinate with grade `k` vanishes
      have hj0 : ∀ M ∈ (⨆ (i : ℤ) (_ : i ≠ k), g22GradeSubmodule i),
          (canonicalParameterLinearEquiv.symm M) j = 0 := by
        intro M hM
        refine Submodule.iSup_induction (fun i : ℤ => ⨆ (_ : i ≠ k), g22GradeSubmodule i) hM
          (motive := fun M : Der => (canonicalParameterLinearEquiv.symm M) j = 0) ?_ (by simp)
          (fun x y hx hy => by simp [map_add, hx, hy])
        intro i x hx
        refine Submodule.iSup_induction (fun _ : i ≠ k => g22GradeSubmodule i) hx
          (motive := fun x : Der => (canonicalParameterLinearEquiv.symm x) j = 0) ?_ (by simp)
          (fun u v hu hv => by simp [map_add, hu, hv])
        intro hik y hy
        exact (mem_g22GradeSubmodule_iff_coord_zero i y).mp hy j (hjk.symm ▸ hik.symm)
      exact hj0 D hDne
    · exact (mem_g22GradeSubmodule_iff_coord_zero k D).mp hDk j hjk
  exact (canonicalParameterLinearEquiv.symm).injective (by
    rw [map_zero]
    funext j
    exact hcoord j)

/-- The finite 5-grade family on `({-2, -1, 0, 1, 2} : Finset ℤ)` is `iSupIndep`. -/
theorem g22GradeSubmodule_finset_iSupIndep :
    iSupIndep (fun k : ({-2, -1, 0, 1, 2} : Finset ℤ) => g22GradeSubmodule k.1) :=
  g22GradeSubmodule_iSupIndep.comp Subtype.val_injective

/-- Internal direct-sum decomposition `Der = ⨁_{k : ℤ} g22GradeSubmodule k`. -/
theorem g22GradeSubmodule_directSum_isInternal :
    DirectSum.IsInternal g22GradeSubmodule :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    g22GradeSubmodule_iSupIndep g22GradeSubmodule_iSup_int_eq_top

/-- Internal direct-sum decomposition restricted to the five active grades `{-2, -1, 0, 1, 2}`. -/
theorem g22GradeSubmodule_five_directSum_isInternal :
    DirectSum.IsInternal (fun k : ({-2, -1, 0, 1, 2} : Finset ℤ) => g22GradeSubmodule k.1) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    g22GradeSubmodule_finset_iSupIndep ?_
  rw [iSup_subtype]
  exact g22GradeSubmodule_iSup_eq_top

/-! ## Section 2: Lie Bracket Grading, Heisenberg Nilradicals & Horizon Nilpotency -/

/-- Lie bracket compatibility with the contact 5-grading: `[g_i, g_j] ⊆ g_{i+j}`. -/
theorem lie_mem_g22GradeSubmodule_add {i j : ℤ} {X Y : Der}
    (hX : X ∈ g22GradeSubmodule i) (hY : Y ∈ g22GradeSubmodule j) :
    ⁅X, Y⁆ ∈ g22GradeSubmodule (i + j) := by
  rw [mem_g22GradeSubmodule_iff] at hX hY ⊢
  rw [leibniz_lie, hX, hY, smul_lie, lie_smul, ← add_smul]
  push_cast
  rfl

/-- Positive Heisenberg nilradical submodule `g_1 ⊕ g_2` (dimension 5). -/
def heisenbergPlusSubmodule : Submodule ℝ Der :=
  g22GradeSubmodule 1 ⊔ g22GradeSubmodule 2

/-- Negative Heisenberg nilradical submodule `g_{-1} ⊕ g_{-2}` (dimension 5). -/
def heisenbergMinusSubmodule : Submodule ℝ Der :=
  g22GradeSubmodule (-1) ⊔ g22GradeSubmodule (-2)

/-- Positive Heisenberg nilradical Lie subalgebra `g_1 ⊕ g_2`. -/
def heisenbergPlus : LieSubalgebra ℝ Der where
  toSubmodule := heisenbergPlusSubmodule
  lie_mem' := by
    intro X Y hX hY
    rcases Submodule.mem_sup.mp hX with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hY with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [add_lie, lie_add, lie_add]
    have h11 : ⁅x₁, y₁⁆ ∈ g22GradeSubmodule 2 := by
      simpa using lie_mem_g22GradeSubmodule_add hx₁ hy₁
    have h12 : ⁅x₁, y₂⁆ = 0 := by
      have hm := lie_mem_g22GradeSubmodule_add hx₁ hy₂
      rw [show (1 : ℤ) + 2 = 3 by norm_num,
        g22GradeSubmodule_eq_bot_of_not_mem 3 (by decide)] at hm
      exact hm
    have h21 : ⁅x₂, y₁⁆ = 0 := by
      have hm := lie_mem_g22GradeSubmodule_add hx₂ hy₁
      rw [show (2 : ℤ) + 1 = 3 by norm_num,
        g22GradeSubmodule_eq_bot_of_not_mem 3 (by decide)] at hm
      exact hm
    have h22 : ⁅x₂, y₂⁆ = 0 := by
      have hm := lie_mem_g22GradeSubmodule_add hx₂ hy₂
      rw [show (2 : ℤ) + 2 = 4 by norm_num,
        g22GradeSubmodule_eq_bot_of_not_mem 4 (by decide)] at hm
      exact hm
    rw [h12, h21, h22, add_zero, zero_add, add_zero]
    exact Submodule.mem_sup_right h11

/-- Negative Heisenberg nilradical Lie subalgebra `g_{-1} ⊕ g_{-2}`. -/
def heisenbergMinus : LieSubalgebra ℝ Der where
  toSubmodule := heisenbergMinusSubmodule
  lie_mem' := by
    intro X Y hX hY
    rcases Submodule.mem_sup.mp hX with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_sup.mp hY with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rw [add_lie, lie_add, lie_add]
    have h11 : ⁅x₁, y₁⁆ ∈ g22GradeSubmodule (-2) := by
      simpa using lie_mem_g22GradeSubmodule_add hx₁ hy₁
    have h12 : ⁅x₁, y₂⁆ = 0 := by
      have hm := lie_mem_g22GradeSubmodule_add hx₁ hy₂
      rw [show (-1 : ℤ) + (-2) = -3 by norm_num,
        g22GradeSubmodule_eq_bot_of_not_mem (-3) (by decide)] at hm
      exact hm
    have h21 : ⁅x₂, y₁⁆ = 0 := by
      have hm := lie_mem_g22GradeSubmodule_add hx₂ hy₁
      rw [show (-2 : ℤ) + (-1) = -3 by norm_num,
        g22GradeSubmodule_eq_bot_of_not_mem (-3) (by decide)] at hm
      exact hm
    have h22 : ⁅x₂, y₂⁆ = 0 := by
      have hm := lie_mem_g22GradeSubmodule_add hx₂ hy₂
      rw [show (-2 : ℤ) + (-2) = -4 by norm_num,
        g22GradeSubmodule_eq_bot_of_not_mem (-4) (by decide)] at hm
      exact hm
    rw [h12, h21, h22, add_zero, zero_add, add_zero]
    exact Submodule.mem_sup_right h11

theorem heisenbergPlus_finrank : Module.finrank ℝ heisenbergPlus = 5 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  have hdisj : Disjoint (g22GradeSubmodule 1) (g22GradeSubmodule 2) :=
    g22GradeSubmodule_pairwise_disjoint (by norm_num)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (g22GradeSubmodule 1) (g22GradeSubmodule 2)
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero,
    g22GradeSubmodule_one_finrank, g22GradeSubmodule_two_finrank] at hdim
  change Module.finrank ℝ heisenbergPlusSubmodule = 5
  unfold heisenbergPlusSubmodule
  linarith

theorem heisenbergMinus_finrank : Module.finrank ℝ heisenbergMinus = 5 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  have hdisj : Disjoint (g22GradeSubmodule (-1)) (g22GradeSubmodule (-2)) :=
    g22GradeSubmodule_pairwise_disjoint (by norm_num)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (g22GradeSubmodule (-1)) (g22GradeSubmodule (-2))
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero,
    g22GradeSubmodule_neg_one_finrank, g22GradeSubmodule_neg_two_finrank] at hdim
  change Module.finrank ℝ heisenbergMinusSubmodule = 5
  unfold heisenbergMinusSubmodule
  linarith

private theorem rootDerivation_bracket_coord (i j k : Fin 14) :
    (canonicalParameterLinearEquiv.symm ⁅rootDerivation i, rootDerivation j⁆) k =
      (derivationParameters (InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket
        (parameterDerivation (CanonicalZornCartanAdjointRootDecomposition.parameterUnit i))
        (parameterDerivation (CanonicalZornCartanAdjointRootDecomposition.parameterUnit j)))) k := by
  change (parameterLinearEquiv.symm (vectorCanonicalLinearEquiv.symm
      ⁅vectorCanonicalLieEquiv (parameterDerivation (CanonicalZornCartanAdjointRootDecomposition.parameterUnit i)),
       vectorCanonicalLieEquiv (parameterDerivation (CanonicalZornCartanAdjointRootDecomposition.parameterUnit j))⁆)) k = _
  rw [← vectorCanonicalLieEquiv.map_lie]
  exact congrFun (congrArg parameterLinearEquiv.symm (vectorCanonicalLieEquiv.symm_apply_apply _)) k

private lemma contactGradeIndex_ne_two_of_ne_12 :
    ∀ k : Fin 14, k ≠ 12 → contactGradeIndex k ≠ 2 := by decide

private lemma contactGradeIndex_ne_neg_two_of_ne_7 :
    ∀ k : Fin 14, k ≠ 7 → contactGradeIndex k ≠ -2 := by decide

private theorem rootDerivation_bracket_eq_smul_of_grade_two (i j : Fin 14)
    (hi : contactGradeIndex i = 1) (hj : contactGradeIndex j = 1) :
    ⁅rootDerivation i, rootDerivation j⁆ =
      ((canonicalParameterLinearEquiv.symm ⁅rootDerivation i, rootDerivation j⁆) 12) •
        rootDerivation 12 := by
  have hmem : ⁅rootDerivation i, rootDerivation j⁆ ∈ g22GradeSubmodule 2 := by
    simpa [hi, hj] using lie_mem_g22GradeSubmodule_add
      (rootDerivation_mem_g22GradeSubmodule i) (rootDerivation_mem_g22GradeSubmodule j)
  have hzero := (mem_g22GradeSubmodule_iff_coord_zero 2 _).mp hmem
  conv_lhs => rw [rootDerivation_decomp ⁅rootDerivation i, rootDerivation j⁆]
  apply Finset.sum_eq_single (12 : Fin 14)
  · intro k _ hk12
    rw [hzero k (contactGradeIndex_ne_two_of_ne_12 k hk12)]
    exact zero_smul ℝ _
  · intro h; exact absurd (Finset.mem_univ (12 : Fin 14)) h

private theorem rootDerivation_bracket_eq_smul_of_grade_neg_two (i j : Fin 14)
    (hi : contactGradeIndex i = -1) (hj : contactGradeIndex j = -1) :
    ⁅rootDerivation i, rootDerivation j⁆ =
      ((canonicalParameterLinearEquiv.symm ⁅rootDerivation i, rootDerivation j⁆) 7) •
        rootDerivation 7 := by
  have hmem : ⁅rootDerivation i, rootDerivation j⁆ ∈ g22GradeSubmodule (-2) := by
    simpa [hi, hj] using lie_mem_g22GradeSubmodule_add
      (rootDerivation_mem_g22GradeSubmodule i) (rootDerivation_mem_g22GradeSubmodule j)
  have hzero := (mem_g22GradeSubmodule_iff_coord_zero (-2) _).mp hmem
  conv_lhs => rw [rootDerivation_decomp ⁅rootDerivation i, rootDerivation j⁆]
  apply Finset.sum_eq_single (7 : Fin 14)
  · intro k _ hk7
    rw [hzero k (contactGradeIndex_ne_neg_two_of_ne_7 k hk7)]
    exact zero_smul ℝ _
  · intro h; exact absurd (Finset.mem_univ (7 : Fin 14)) h

theorem bracket_root1_root11 :
    ⁅rootDerivation 1, rootDerivation 11⁆ = -rootDerivation 12 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_two 1 11 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem bracket_root8_root9 :
    ⁅rootDerivation 8, rootDerivation 9⁆ = (-3 : ℝ) • rootDerivation 12 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_two 8 9 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem bracket_root1_root8 : ⁅rootDerivation 1, rootDerivation 8⁆ = 0 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_two 1 8 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem bracket_root1_root9 : ⁅rootDerivation 1, rootDerivation 9⁆ = 0 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_two 1 9 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem bracket_root8_root11 : ⁅rootDerivation 8, rootDerivation 11⁆ = 0 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_two 8 11 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem bracket_root9_root11 : ⁅rootDerivation 9, rootDerivation 11⁆ = 0 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_two 9 11 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

/-- `rootDerivation 12` spans the center of `heisenbergPlus`: it commutes with every element
of `heisenbergPlus`. -/
theorem bracket_root12_heisenbergPlus (D : Der) (hD : D ∈ heisenbergPlus) :
    ⁅rootDerivation 12, D⁆ = 0 := by
  rcases Submodule.mem_sup.mp hD with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [lie_add]
  have h1 : ⁅rootDerivation 12, d₁⁆ = 0 := by
    have hm := lie_mem_g22GradeSubmodule_add (rootDerivation_mem_g22GradeSubmodule 12) hd₁
    rw [show (contactGradeIndex 12 : ℤ) + 1 = 3 by decide,
      g22GradeSubmodule_eq_bot_of_not_mem 3 (by decide)] at hm
    exact (Submodule.mem_bot ℝ).mp hm
  have h2 : ⁅rootDerivation 12, d₂⁆ = 0 := by
    have hm := lie_mem_g22GradeSubmodule_add (rootDerivation_mem_g22GradeSubmodule 12) hd₂
    rw [show (contactGradeIndex 12 : ℤ) + 2 = 4 by decide,
      g22GradeSubmodule_eq_bot_of_not_mem 4 (by decide)] at hm
    exact (Submodule.mem_bot ℝ).mp hm
  rw [h1, h2, add_zero]

/-- `rootDerivation 7` commutes with every element of `heisenbergMinus`. -/
theorem bracket_root7_heisenbergMinus (D : Der) (hD : D ∈ heisenbergMinus) :
    ⁅rootDerivation 7, D⁆ = 0 := by
  rcases Submodule.mem_sup.mp hD with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
  rw [lie_add]
  have h1 : ⁅rootDerivation 7, d₁⁆ = 0 := by
    have hm := lie_mem_g22GradeSubmodule_add (rootDerivation_mem_g22GradeSubmodule 7) hd₁
    rw [show (contactGradeIndex 7 : ℤ) + (-1) = -3 by decide,
      g22GradeSubmodule_eq_bot_of_not_mem (-3) (by decide)] at hm
    exact (Submodule.mem_bot ℝ).mp hm
  have h2 : ⁅rootDerivation 7, d₂⁆ = 0 := by
    have hm := lie_mem_g22GradeSubmodule_add (rootDerivation_mem_g22GradeSubmodule 7) hd₂
    rw [show (contactGradeIndex 7 : ℤ) + (-2) = -4 by decide,
      g22GradeSubmodule_eq_bot_of_not_mem (-4) (by decide)] at hm
    exact (Submodule.mem_bot ℝ).mp hm
  rw [h1, h2, add_zero]

/-- Symplectic pairing on `g_{-1}` landing in `g_{-2}` (`⁅E₂, E₅⁆ = -E₇`, `⁅E₃, E₄⁆ = 3 E₇`). -/
theorem bracket_root2_root5 : ⁅rootDerivation 2, rootDerivation 5⁆ = -rootDerivation 7 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_neg_two 2 5 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem bracket_root3_root4 :
    ⁅rootDerivation 3, rootDerivation 4⁆ = (3 : ℝ) • rootDerivation 7 := by
  rw [rootDerivation_bracket_eq_smul_of_grade_neg_two 3 4 rfl rfl]
  rw [rootDerivation_bracket_coord]
  norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
    InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg,
    parameterDerivation, parameterAction,
    CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]

theorem heisenbergPlus_nonabelian :
    ⁅rootDerivation 1, rootDerivation 11⁆ ≠ 0 := by
  rw [bracket_root1_root11]
  exact neg_ne_zero.mpr (rootDerivation_ne_zero 12)

/-- Horizon index-2 nilpotency: `(rootDerivation 12 : EndCZ)^2 = 0` on `CanonicalZorn`. -/
theorem rootDerivation12_sq_zero : (rootDerivation 12 : EndCZ) ^ 2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  intro Z
  change ((rootDerivation 12 : EndCZ) ((rootDerivation 12 : EndCZ) Z)) = 0
  have h12 : (rootDerivation 12 : EndCZ) =
      vectorToCanonicalEnd (parameterDerivation
        (CanonicalZornCartanAdjointRootDecomposition.parameterUnit 12)) := by
    rfl
  rw [h12]
  apply canonicalVectorEquiv.injective
  simp only [vectorToCanonicalEnd_apply, Equiv.apply_symm_apply, canonicalVectorEquiv_zero]
  apply InfoGeometry.Algebra.ZornVectorMatrix.ext <;>
    simp [parameterDerivation, parameterAction,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit]
  all_goals try (funext i; fin_cases i <;> simp)

/-- Opposite horizon index-2 nilpotency: `(rootDerivation 7 : EndCZ)^2 = 0` on `CanonicalZorn`. -/
theorem rootDerivation7_sq_zero : (rootDerivation 7 : EndCZ) ^ 2 = 0 := by
  rw [sq]
  apply LinearMap.ext
  intro Z
  change ((rootDerivation 7 : EndCZ) ((rootDerivation 7 : EndCZ) Z)) = 0
  have h7 : (rootDerivation 7 : EndCZ) =
      vectorToCanonicalEnd (parameterDerivation
        (CanonicalZornCartanAdjointRootDecomposition.parameterUnit 7)) := by
    rfl
  rw [h7]
  apply canonicalVectorEquiv.injective
  simp only [vectorToCanonicalEnd_apply, Equiv.apply_symm_apply, canonicalVectorEquiv_zero]
  apply InfoGeometry.Algebra.ZornVectorMatrix.ext <;>
    simp [parameterDerivation, parameterAction,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit]
  all_goals try (funext i; fin_cases i <;> simp)

/-! ## Section 3: Grade-0 Isomorphism `g₂₂GradeZeroSubalgebra ≃ₗ⁅ℝ⁆ (SO21 × ℝ)` -/

/-- The 4-dimensional grade-0 Lie subalgebra `g_0 ⊂ Der`. -/
def g22GradeZeroSubalgebra : LieSubalgebra ℝ Der where
  toSubmodule := g22GradeSubmodule 0
  lie_mem' := by
    intro X Y hX hY
    simpa using lie_mem_g22GradeSubmodule_add hX hY

theorem g22GradeZeroSubalgebra_finrank :
    Module.finrank ℝ g22GradeZeroSubalgebra = 4 :=
  g22GradeSubmodule_zero_finrank

/-- Standard $\mathfrak{sl}(2,\mathbb{R})$ triple inside `g_0`. -/
def sl2H : Der := rootDerivation 6 + rootDerivation 13
def sl2E : Der := rootDerivation 10
def sl2F : Der := rootDerivation 0

theorem sl2H_eq_axialCartan :
    sl2H = axialCartanLieEquiv ⟨![2, -1, -1], by
      change ∑ i : Fin 3, (![2, -1, -1] : Fin 3 → ℝ) i = 0
      simp [Fin.sum_univ_three]; norm_num⟩ := by
  apply canonicalParameterLinearEquiv.symm.injective
  rw [sl2H, map_add]
  change (canonicalParameterLinearEquiv.symm (canonicalParameterLinearEquiv
      (CanonicalZornCartanAdjointRootDecomposition.parameterUnit 6)) +
    canonicalParameterLinearEquiv.symm (canonicalParameterLinearEquiv
      (CanonicalZornCartanAdjointRootDecomposition.parameterUnit 13))) =
    parameterLinearEquiv.symm (vectorCanonicalLinearEquiv.symm
      (axialCartanDerivationLinear ⟨![2, -1, -1], _⟩))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  funext j
  fin_cases j <;>
    simp [parameterLinearEquiv, vectorCanonicalLinearEquiv, canonicalToVectorDerivation,
      derivationParameters, axialCartanDerivationLinear, axialCartanDerivation,
      axialCartanEnd, canonicalVectorEquiv,
      InfoGeometry.Algebra.ZornVectorMatrix.E22,
      InfoGeometry.Algebra.ZornVectorMatrix.U,
      InfoGeometry.Algebra.ZornVectorMatrix.V,
      InfoGeometry.Algebra.ZornVec3.basis,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit] <;>
    norm_num

theorem bracket_sl2H_sl2E : ⁅sl2H, sl2E⁆ = (2 : ℝ) • sl2E := by
  rw [sl2H_eq_axialCartan, sl2E]
  have h := adCartan_rootDerivation ⟨![2, -1, -1], by
    change ∑ i : Fin 3, (![2, -1, -1] : Fin 3 → ℝ) i = 0
    simp [Fin.sum_univ_three]; norm_num⟩ 10
  rw [adCartan_apply] at h
  have hw : rootWeight 10 ⟨![2, -1, -1], by
      change ∑ i : Fin 3, (![2, -1, -1] : Fin 3 → ℝ) i = 0
      simp [Fin.sum_univ_three]; norm_num⟩ = 2 := by
    simp [rootWeight, coordWeight]
  simpa [hw] using h

theorem bracket_sl2H_sl2F : ⁅sl2H, sl2F⁆ = (-2 : ℝ) • sl2F := by
  rw [sl2H_eq_axialCartan, sl2F]
  have h := adCartan_rootDerivation ⟨![2, -1, -1], by
    change ∑ i : Fin 3, (![2, -1, -1] : Fin 3 → ℝ) i = 0
    simp [Fin.sum_univ_three]; norm_num⟩ 0
  rw [adCartan_apply] at h
  have hw : rootWeight 0 ⟨![2, -1, -1], by
      change ∑ i : Fin 3, (![2, -1, -1] : Fin 3 → ℝ) i = 0
      simp [Fin.sum_univ_three]; norm_num⟩ = -2 := by
    simp [rootWeight, coordWeight]
  simpa [hw] using h

theorem bracket_sl2E_sl2F : ⁅sl2E, sl2F⁆ = sl2H := by
  rw [sl2E, sl2F, sl2H]
  have h0 : rootDerivation 10 ∈ jointEigenspace (rootWeight 10) := by
    rw [jointEigenspace_eq_span_rootDerivation 10 (by decide) (by decide)]
    exact Submodule.mem_span_singleton_self _
  have h10 : rootDerivation 0 ∈ jointEigenspace (rootWeight 0) := by
    rw [jointEigenspace_eq_span_rootDerivation 0 (by decide) (by decide)]
    exact Submodule.mem_span_singleton_self _
  have hmem : ⁅rootDerivation 10, rootDerivation 0⁆ ∈ jointEigenspace 0 := by
    have hsum : rootWeight 10 + rootWeight 0 = 0 := by
      ext k
      change rootWeight 10 k + rootWeight 0 k = 0
      rw [rootWeight_neg_pair_0_10 k, neg_add_cancel]
    simpa [hsum] using lie_mem_jointEigenspace_add (rootWeight 10) (rootWeight 0) h0 h10
  have hc6 : (canonicalParameterLinearEquiv.symm ⁅rootDerivation 10, rootDerivation 0⁆) 6 = 1 := by
    rw [rootDerivation_bracket_coord]
    norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
      InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
      InfoGeometry.Algebra.ZornVectorMatrix.neg,
      parameterDerivation, parameterAction,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
      InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]
  have hc13 : (canonicalParameterLinearEquiv.symm ⁅rootDerivation 10, rootDerivation 0⁆) 13 = 1 := by
    rw [rootDerivation_bracket_coord]
    norm_num [derivationParameters, InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket_apply,
      InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.add,
      InfoGeometry.Algebra.ZornVectorMatrix.neg,
      parameterDerivation, parameterAction,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
      InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis]
  have hzero (j : Fin 14) (hj6 : j ≠ 6) (hj13 : j ≠ 13) :
      (canonicalParameterLinearEquiv.symm ⁅rootDerivation 10, rootDerivation 0⁆) j = 0 :=
    jointEigenspace_zero_coordinate hmem j hj6 hj13
  have hru : ∀ k : Fin 14,
      canonicalParameterLinearEquiv.symm (rootDerivation k) =
        CanonicalZornCartanAdjointRootDecomposition.parameterUnit k :=
    fun k => LinearEquiv.symm_apply_apply _ _
  conv_lhs => rw [rootDerivation_decomp ⁅rootDerivation 10, rootDerivation 0⁆]
  apply canonicalParameterLinearEquiv.symm.injective
  simp only [sl2H, map_sum, map_add, map_smul, hru]
  funext j
  fin_cases j <;>
    simp [CanonicalZornCartanAdjointRootDecomposition.parameterUnit, hc6, hc13,
      Finset.sum_ite_eq'] <;>
    apply hzero <;> simp [contactGradeIndex]

theorem sl2H_ne_zero : sl2H ≠ 0 := by
  intro h
  have hc := congrArg (fun D : Der => (canonicalParameterLinearEquiv.symm D) 6) h
  simp [sl2H, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit] at hc

theorem isSl2Triple_sl2 : IsSl2Triple sl2H sl2E sl2F where
  h_ne_zero := sl2H_ne_zero
  lie_e_f := bracket_sl2E_sl2F
  lie_h_e_nsmul := by simpa [two_smul] using bracket_sl2H_sl2E
  lie_h_f_nsmul := by simpa [two_smul] using bracket_sl2H_sl2F

theorem sl2H_mem_gradeZero : sl2H ∈ g22GradeZeroSubalgebra :=
  Submodule.add_mem _ (rootDerivation_mem_g22GradeSubmodule 6)
    (rootDerivation_mem_g22GradeSubmodule 13)

theorem sl2E_mem_gradeZero : sl2E ∈ g22GradeZeroSubalgebra :=
  rootDerivation_mem_g22GradeSubmodule 10

theorem sl2F_mem_gradeZero : sl2F ∈ g22GradeZeroSubalgebra :=
  rootDerivation_mem_g22GradeSubmodule 0

theorem contactEulerElement_mem_gradeZero :
    contactEulerElement ∈ g22GradeZeroSubalgebra := by
  rw [contactEulerElement_eq]
  exact Submodule.add_mem _ (Submodule.neg_mem _ (rootDerivation_mem_g22GradeSubmodule 6))
    (rootDerivation_mem_g22GradeSubmodule 13)

theorem bracket_contactEulerElement_sl2H : ⁅contactEulerElement, sl2H⁆ = 0 := by
  simpa using (mem_g22GradeSubmodule_iff 0 sl2H).mp sl2H_mem_gradeZero

theorem bracket_contactEulerElement_sl2E : ⁅contactEulerElement, sl2E⁆ = 0 := by
  simpa using (mem_g22GradeSubmodule_iff 0 sl2E).mp sl2E_mem_gradeZero

theorem bracket_contactEulerElement_sl2F : ⁅contactEulerElement, sl2F⁆ = 0 := by
  simpa using (mem_g22GradeSubmodule_iff 0 sl2F).mp sl2F_mem_gradeZero

/-- Concrete `3 × 3` Lorentz Lie algebra `so(2,1)` skew-adjoint with respect to
`eta21 = diag(1, -1, -1)` (reusing `Barbaresco2020Souriau.eta21`). -/
abbrev SO21 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  skewAdjointMatricesLieSubalgebra InfoGeometry.Canonical.Barbaresco2020Souriau.eta21

lemma mem_SO21_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ SO21 ↔ Aᵀ * InfoGeometry.Canonical.Barbaresco2020Souriau.eta21 +
      InfoGeometry.Canonical.Barbaresco2020Souriau.eta21 * A = 0 := by
  change A ∈ skewAdjointMatricesSubmodule _ ↔ _
  rw [mem_skewAdjointMatricesSubmodule]
  change Aᵀ * InfoGeometry.Canonical.Barbaresco2020Souriau.eta21 =
      InfoGeometry.Canonical.Barbaresco2020Souriau.eta21 * (-A) ↔ _
  rw [Matrix.mul_neg, eq_neg_iff_add_eq_zero]

def so21L0 : SO21 := ⟨InfoGeometry.Canonical.Barbaresco2020Souriau.so21J, by
  rw [mem_SO21_iff]
  exact InfoGeometry.Canonical.Barbaresco2020Souriau.so21J_lorentz_infinitesimal⟩

def so21K1 : SO21 := ⟨InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx, by
  rw [mem_SO21_iff]
  exact InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx_lorentz_infinitesimal⟩

def so21K2 : SO21 := ⟨InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky, by
  rw [mem_SO21_iff]
  exact InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky_lorentz_infinitesimal⟩

/-- Explicit non-commutativity witness for the concrete `3 × 3` `so(2,1)` matrix Lie algebra. -/
theorem so21_matrix_noncommutative :
    InfoGeometry.Canonical.Barbaresco2020Souriau.so21J *
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx ≠
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx *
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21J := by
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) h
  norm_num [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
    InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
    Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- Explicit non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix3_noncommutative_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
   InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
   so21_matrix_noncommutative⟩

/-- Explicit non-commutativity witness in `SO21`: `⁅so21L0, so21K1⁆ ≠ 0`. -/
theorem so21_bracket_noncommutative : ⁅so21L0, so21K1⁆ ≠ 0 := by
  intro h
  have h02 := congrArg (fun A : SO21 => A.1 0 2) h
  have hne : (⁅so21L0, so21K1⁆ : SO21).1 0 2 = 1 := by
    change (InfoGeometry.Canonical.Barbaresco2020Souriau.so21J *
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx -
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx *
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21J) 0 2 = 1
    norm_num [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
      Matrix.mul_apply, Fin.sum_univ_three]
  norm_num [hne] at h02

/-- The `so(2,1) ⊕ ℝ` basis inside `g22GradeZeroSubalgebra`. -/
def g22GradeZeroL0 : g22GradeZeroSubalgebra :=
  ⟨(1 / 2 : ℝ) • (sl2E - sl2F),
    Submodule.smul_mem _ _ (Submodule.sub_mem _ sl2E_mem_gradeZero sl2F_mem_gradeZero)⟩

def g22GradeZeroK1 : g22GradeZeroSubalgebra :=
  ⟨(1 / 2 : ℝ) • (sl2E + sl2F),
    Submodule.smul_mem _ _ (Submodule.add_mem _ sl2E_mem_gradeZero sl2F_mem_gradeZero)⟩

def g22GradeZeroK2 : g22GradeZeroSubalgebra :=
  ⟨(1 / 2 : ℝ) • sl2H,
    Submodule.smul_mem _ _ sl2H_mem_gradeZero⟩

def g22GradeZeroZ : g22GradeZeroSubalgebra :=
  ⟨contactEulerElement, contactEulerElement_mem_gradeZero⟩

private lemma so21_matrix_coords {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A ∈ SO21) :
    A = A 2 1 • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      A 0 1 • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      A 0 2 • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky := by
  rw [mem_SO21_iff] at hA
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hA
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hA
  have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hA
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hA
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hA
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hA
  simp [InfoGeometry.Canonical.Barbaresco2020Souriau.eta21, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h00 h11 h22 h01 h02 h12
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
    linarith

private lemma gradeZero_params_support (D : g22GradeZeroSubalgebra) :
    (canonicalParameterLinearEquiv.symm D.1) 0 • rootDerivation 0 +
      (canonicalParameterLinearEquiv.symm D.1) 6 • rootDerivation 6 +
      (canonicalParameterLinearEquiv.symm D.1) 10 • rootDerivation 10 +
      (canonicalParameterLinearEquiv.symm D.1) 13 • rootDerivation 13 = D.1 := by
  have hzero := (mem_g22GradeSubmodule_iff_coord_zero 0 D.1).mp D.2
  conv_rhs => rw [rootDerivation_decomp D.1]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h1 : (canonicalParameterLinearEquiv.symm D.1) 1 = 0 := hzero 1 (by decide)
  have h2 : (canonicalParameterLinearEquiv.symm D.1) 2 = 0 := hzero 2 (by decide)
  have h3 : (canonicalParameterLinearEquiv.symm D.1) 3 = 0 := hzero 3 (by decide)
  have h4 : (canonicalParameterLinearEquiv.symm D.1) 4 = 0 := hzero 4 (by decide)
  have h5 : (canonicalParameterLinearEquiv.symm D.1) 5 = 0 := hzero 5 (by decide)
  have h7 : (canonicalParameterLinearEquiv.symm D.1) 7 = 0 := hzero 7 (by decide)
  have h8 : (canonicalParameterLinearEquiv.symm D.1) 8 = 0 := hzero 8 (by decide)
  have h9 : (canonicalParameterLinearEquiv.symm D.1) 9 = 0 := hzero 9 (by decide)
  have h11 : (canonicalParameterLinearEquiv.symm D.1) 11 = 0 := hzero 11 (by decide)
  have h12 : (canonicalParameterLinearEquiv.symm D.1) 12 = 0 := hzero 12 (by decide)
  simp [h1, h2, h3, h4, h5, h7, h8, h9, h11, h12]
  abel

private def gradeZeroToSO21ProdRealFun (D : g22GradeZeroSubalgebra) : SO21 × ℝ :=
  let p := canonicalParameterLinearEquiv.symm D.1
  (⟨(p 10 - p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
    (p 10 + p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
    (p 6 + p 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky,
    SO21.add_mem
      (SO21.add_mem (SO21.smul_mem _ so21L0.2) (SO21.smul_mem _ so21K1.2))
      (SO21.smul_mem _ so21K2.2)⟩,
   (p 13 - p 6) / 2)

private def so21ProdRealToGradeZeroParams (x : SO21 × ℝ) : Params :=
  let b0 := x.1.1 2 1
  let a1 := x.1.1 0 1
  let a2 := x.1.1 0 2
  let z := x.2
  fun j =>
    if j = 0 then (a1 - b0) / 2
    else if j = 6 then a2 / 2 - z
    else if j = 10 then (a1 + b0) / 2
    else if j = 13 then a2 / 2 + z
    else 0

private def so21ProdRealToGradeZeroFun (x : SO21 × ℝ) : g22GradeZeroSubalgebra :=
  ⟨canonicalParameterLinearEquiv (so21ProdRealToGradeZeroParams x), by
    change canonicalParameterLinearEquiv (so21ProdRealToGradeZeroParams x) ∈ g22GradeSubmodule 0
    rw [mem_g22GradeSubmodule_iff_coord_zero]
    intro j hj
    rw [LinearEquiv.symm_apply_apply]
    fin_cases j <;> simp [so21ProdRealToGradeZeroParams, contactGradeIndex] at hj ⊢⟩

private lemma gradeZero_left_inv (D : g22GradeZeroSubalgebra) :
    so21ProdRealToGradeZeroFun (gradeZeroToSO21ProdRealFun D) = D := by
  apply Subtype.ext
  apply canonicalParameterLinearEquiv.symm.injective
  dsimp only [so21ProdRealToGradeZeroFun]
  rw [LinearEquiv.symm_apply_apply]
  have hzero := (mem_g22GradeSubmodule_iff_coord_zero 0 D.1).mp D.2
  funext j
  fin_cases j <;>
    simp [so21ProdRealToGradeZeroParams, gradeZeroToSO21ProdRealFun,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
    try { exact (hzero _ (by simp [contactGradeIndex])).symm } <;>
    ring

private lemma gradeZero_right_inv (x : SO21 × ℝ) :
    gradeZeroToSO21ProdRealFun (so21ProdRealToGradeZeroFun x) = x := by
  rcases x with ⟨A, z⟩
  apply Prod.ext
  · apply Subtype.ext
    have hA := so21_matrix_coords A.2
    conv_rhs => rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradeZeroToSO21ProdRealFun, so21ProdRealToGradeZeroFun,
        so21ProdRealToGradeZeroParams,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      ring
  · simp [gradeZeroToSO21ProdRealFun, so21ProdRealToGradeZeroFun,
      so21ProdRealToGradeZeroParams]

private lemma so21_bracket_coords (p0 p6 p10 p13 q0 q6 q10 q13 : ℝ) (i j : Fin 3) :
    ((((p6 + p13) * q10 - (q6 + q13) * p10 - ((q6 + q13) * p0 - (p6 + p13) * q0)) •
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      ((p6 + p13) * q10 - (q6 + q13) * p10 + ((q6 + q13) * p0 - (p6 + p13) * q0)) •
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      ((p10 * q0 - q10 * p0) + (p10 * q0 - q10 * p0)) •
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) : Matrix (Fin 3) (Fin 3) ℝ) i j =
    (((p10 - p0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      (p10 + p0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      (p6 + p13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) *
     ((q10 - q0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      (q10 + q0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      (q6 + q13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) -
     ((q10 - q0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      (q10 + q0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      (q6 + q13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) *
     ((p10 - p0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      (p10 + p0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      (p6 + p13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
      InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
    ring

/-- Explicit Lie algebra isomorphism `g22GradeZeroSubalgebra ≃ₗ⁅ℝ⁆ (SO21 × ℝ)`. -/
def g22GradeZeroLieEquiv : g22GradeZeroSubalgebra ≃ₗ⁅ℝ⁆ (SO21 × ℝ) where
  toFun := gradeZeroToSO21ProdRealFun
  invFun := so21ProdRealToGradeZeroFun
  left_inv := gradeZero_left_inv
  right_inv := gradeZero_right_inv
  map_add' D E := by
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gradeZeroToSO21ProdRealFun,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
        ring
    · simp [gradeZeroToSO21ProdRealFun]
      ring
  map_smul' r D := by
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gradeZeroToSO21ProdRealFun,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
        ring
    · simp [gradeZeroToSO21ProdRealFun]
      ring
  map_lie' {D E} := by
    let p := canonicalParameterLinearEquiv.symm D.1
    let q := canonicalParameterLinearEquiv.symm E.1
    have hDE_param :
        canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 =
          fun k : Fin 14 =>
            if k = 0 then (q 6 + q 13) * p 0 - (p 6 + p 13) * q 0
            else if k = 6 then p 10 * q 0 - q 10 * p 0
            else if k = 10 then (p 6 + p 13) * q 10 - (q 6 + q 13) * p 10
            else if k = 13 then p 10 * q 0 - q 10 * p 0
            else 0 := by
      have hD : D.1 = p 0 • sl2F + p 10 • sl2E +
          ((p 6 + p 13) / 2) • sl2H + ((p 13 - p 6) / 2) • contactEulerElement := by
        rw [← gradeZero_params_support D]
        simp only [sl2F, sl2E, sl2H, contactEulerElement_eq, smul_add, smul_neg]
        module
      have hE : E.1 = q 0 • sl2F + q 10 • sl2E +
          ((q 6 + q 13) / 2) • sl2H + ((q 13 - q 6) / 2) • contactEulerElement := by
        rw [← gradeZero_params_support E]
        simp only [sl2F, sl2E, sl2H, contactEulerElement_eq, smul_add, smul_neg]
        module
      have hFE : ⁅sl2F, sl2E⁆ = -sl2H := by rw [← lie_skew, bracket_sl2E_sl2F]
      have hEH : ⁅sl2E, sl2H⁆ = (-2 : ℝ) • sl2E := by
        rw [← lie_skew, bracket_sl2H_sl2E, ← neg_smul]
      have hFH : ⁅sl2F, sl2H⁆ = (2 : ℝ) • sl2F := by
        rw [← lie_skew, bracket_sl2H_sl2F, neg_smul, neg_neg]
      have hZE : ⁅contactEulerElement, sl2E⁆ = 0 := bracket_contactEulerElement_sl2E
      have hZF : ⁅contactEulerElement, sl2F⁆ = 0 := bracket_contactEulerElement_sl2F
      have hZH : ⁅contactEulerElement, sl2H⁆ = 0 := bracket_contactEulerElement_sl2H
      have hEZ : ⁅sl2E, contactEulerElement⁆ = 0 := by rw [← lie_skew, hZE, neg_zero]
      have hFZ : ⁅sl2F, contactEulerElement⁆ = 0 := by rw [← lie_skew, hZF, neg_zero]
      have hHZ : ⁅sl2H, contactEulerElement⁆ = 0 := by rw [← lie_skew, hZH, neg_zero]
      have hbr : ⁅D, E⁆.1 =
          ((q 6 + q 13) * p 0 - (p 6 + p 13) * q 0) • sl2F +
          ((p 6 + p 13) * q 10 - (q 6 + q 13) * p 10) • sl2E +
          (p 10 * q 0 - q 10 * p 0) • sl2H := by
        change ⁅D.1, E.1⁆ = _
        conv_lhs => rw [hD, hE]
        simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self,
          bracket_sl2E_sl2F, bracket_sl2H_sl2E, bracket_sl2H_sl2F,
          hFE, hEH, hFH, hZE, hZF, hZH, hEZ, hFZ, hHZ, smul_zero, add_zero, zero_add]
        module
      rw [hbr]
      simp only [sl2F, sl2E, sl2H, map_add, map_smul, rootDerivation,
        LinearEquiv.symm_apply_apply]
      funext k
      fin_cases k <;>
        simp [CanonicalZornCartanAdjointRootDecomposition.parameterUnit] <;>
        ring
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      have h0 : canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 0 =
          (q 6 + q 13) * p 0 - (p 6 + p 13) * q 0 := by simpa using congrFun hDE_param 0
      have h6 : canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 6 =
          p 10 * q 0 - q 10 * p 0 := by simpa using congrFun hDE_param 6
      have h10 : canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 10 =
          (p 6 + p 13) * q 10 - (q 6 + q 13) * p 10 := by simpa using congrFun hDE_param 10
      have h13 : canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 13 =
          p 10 * q 0 - q 10 * p 0 := by simpa using congrFun hDE_param 13
      dsimp only [gradeZeroToSO21ProdRealFun]
      change (((⁅D, E⁆.1 |> canonicalParameterLinearEquiv.symm) 10 -
            (⁅D, E⁆.1 |> canonicalParameterLinearEquiv.symm) 0) •
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
        ((⁅D, E⁆.1 |> canonicalParameterLinearEquiv.symm) 10 +
            (⁅D, E⁆.1 |> canonicalParameterLinearEquiv.symm) 0) •
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
        ((⁅D, E⁆.1 |> canonicalParameterLinearEquiv.symm) 6 +
            (⁅D, E⁆.1 |> canonicalParameterLinearEquiv.symm) 13) •
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) i j =
        (((p 10 - p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
          (p 10 + p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
          (p 6 + p 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) *
         ((q 10 - q 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
          (q 10 + q 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
          (q 6 + q 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) -
         ((q 10 - q 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
          (q 10 + q 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
          (q 6 + q 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky) *
         ((p 10 - p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
          (p 10 + p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
          (p 6 + p 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky)) i j
      rw [h0, h6, h10, h13]
      exact so21_bracket_coords (p 0) (p 6) (p 10) (p 13) (q 0) (q 6) (q 10) (q 13) i j
    · have h6 : canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 6 =
          p 10 * q 0 - q 10 * p 0 := by simpa using congrFun hDE_param 6
      have h13 : canonicalParameterLinearEquiv.symm ⁅D, E⁆.1 13 =
          p 10 * q 0 - q 10 * p 0 := by simpa using congrFun hDE_param 13
      have hr : (⁅gradeZeroToSO21ProdRealFun D, gradeZeroToSO21ProdRealFun E⁆).2 = 0 := by
        simp [LieAlgebra.Prod.bracket_apply, LieRing.of_associative_ring_bracket]
        ring
      rw [hr]
      dsimp only [gradeZeroToSO21ProdRealFun]
      rw [h6, h13]
      ring

theorem g22GradeZeroLieEquiv_L0 :
    g22GradeZeroLieEquiv g22GradeZeroL0 = (so21L0, 0) := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroL0,
        sl2E, sl2F, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
        so21L0, InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      norm_num
  · simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroL0,
      sl2E, sl2F, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit]

theorem g22GradeZeroLieEquiv_K1 :
    g22GradeZeroLieEquiv g22GradeZeroK1 = (so21K1, 0) := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroK1,
        sl2E, sl2F, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
        so21K1, InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      norm_num
  · simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroK1,
      sl2E, sl2F, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit]

theorem g22GradeZeroLieEquiv_K2 :
    g22GradeZeroLieEquiv g22GradeZeroK2 = (so21K2, 0) := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroK2,
        sl2H, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
        so21K2, InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      norm_num
  · simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroK2,
      sl2H, rootDerivation, CanonicalZornCartanAdjointRootDecomposition.parameterUnit]

theorem g22GradeZeroLieEquiv_Z :
    g22GradeZeroLieEquiv g22GradeZeroZ = (0, 1) := by
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroZ,
        contactEulerElement_eq, rootDerivation,
        CanonicalZornCartanAdjointRootDecomposition.parameterUnit,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky]
  · simp [g22GradeZeroLieEquiv, gradeZeroToSO21ProdRealFun, g22GradeZeroZ,
      contactEulerElement_eq, rootDerivation,
      CanonicalZornCartanAdjointRootDecomposition.parameterUnit]

/-! ## Section 4: Euler Grading Invariance, Kantor–Tanaka Quintic Identity & Killing Orthogonality -/

/-- Adjoint endomorphism `ad(contactEulerElement)` on `Der`. -/
def adContactEuler : Module.End ℝ Der :=
  LieAlgebra.ad ℝ Der contactEulerElement

@[simp] theorem adContactEuler_apply (D : Der) :
    adContactEuler D = ⁅contactEulerElement, D⁆ := rfl

theorem mem_g22GradeSubmodule_iff_adContactEuler (k : ℤ) (D : Der) :
    D ∈ g22GradeSubmodule k ↔ adContactEuler D = (k : ℝ) • D :=
  Iff.rfl

/-- Conjugation by `zornFlowRealAut contactEulerElement t` fixes `contactEulerElement`. -/
theorem conjugateCanonicalDerivation_contactEuler_fixes_self (t : ℝ) :
    conjugateCanonicalDerivation (zornFlowRealAut contactEulerElement t) contactEulerElement =
      contactEulerElement := by
  apply Subtype.ext
  apply LinearMap.ext
  intro Z
  change zornFlowLinearEquiv contactEulerElement.1 t
      (contactEulerElement.1 ((zornFlowLinearEquiv contactEulerElement.1 t).symm Z)) =
    contactEulerElement.1 Z
  have hcomm : contactEulerElement.1 (zornFlowLinearEquiv contactEulerElement.1 t
      ((zornFlowLinearEquiv contactEulerElement.1 t).symm Z)) =
      zornFlowLinearEquiv contactEulerElement.1 t
        (contactEulerElement.1 ((zornFlowLinearEquiv contactEulerElement.1 t).symm Z)) := by
    apply InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE.injective
    rw [← coordEnd_apply_coordLE, coordLE_zornFlowLinearEquiv, coordLE_zornFlowLinearEquiv,
      ← coordEnd_apply_coordLE]
    exact ContinuousDerivationExponential.flow_map_linear (coordEnd contactEulerElement.1) t _
  rw [← hcomm, LinearEquiv.apply_symm_apply]

/-- Every contact grade `g22GradeSubmodule k` is invariant under the 1-parameter Euler
automorphism subgroup `zornFlowRealAut contactEulerElement t` acting by conjugation on `Der`. -/
theorem conjugateCanonicalDerivation_contactEuler_preserves_grade (k : ℤ) (t : ℝ)
    {D : Der} (hD : D ∈ g22GradeSubmodule k) :
    conjugateCanonicalDerivation (zornFlowRealAut contactEulerElement t) D ∈
      g22GradeSubmodule k := by
  rw [mem_g22GradeSubmodule_iff] at hD ⊢
  let φ := zornFlowRealAut contactEulerElement t
  calc
    ⁅contactEulerElement, conjugateCanonicalDerivation φ D⁆ =
        ⁅conjugateCanonicalDerivation φ contactEulerElement,
          conjugateCanonicalDerivation φ D⁆ := by
      rw [conjugateCanonicalDerivation_contactEuler_fixes_self t]
    _ = conjugateCanonicalDerivation φ ⁅contactEulerElement, D⁆ :=
      (conjugateCanonicalDerivation φ).map_lie _ _ |>.symm
    _ = conjugateCanonicalDerivation φ ((k : ℝ) • D) := by rw [hD]
    _ = (k : ℝ) • conjugateCanonicalDerivation φ D := map_smul _ _ _

/-- Each contact grade `g22GradeSubmodule k` is fixed setwise by the Euler flow `zornFlowRealAut contactEulerElement t`. -/
theorem conjugateCanonicalDerivation_contactEuler_grade_map (k : ℤ) (t : ℝ) :
    (g22GradeSubmodule k).map
        (conjugateCanonicalDerivation (zornFlowRealAut contactEulerElement t)).toLinearMap =
      g22GradeSubmodule k := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨D, hD, rfl⟩
    exact conjugateCanonicalDerivation_contactEuler_preserves_grade k t hD
  · exact (conjugateCanonicalDerivation (zornFlowRealAut contactEulerElement t)).toLinearEquiv.finrank_map_eq
      (g22GradeSubmodule k)

/-- Explicit action of `zornFlowRealAut contactEulerElement t` on `CZ`: it agrees identically
with `axialCartanFlow contactEulerWeight.1 t`. -/
theorem zornFlowLinearEquiv_contactEuler (t : ℝ) (Z : CZ) :
    zornFlowLinearEquiv contactEulerElement.1 t Z =
      axialCartanFlow contactEulerWeight.1 t Z := by
  let g : ℝ → InfoGeometry.Algebra.FiniteSpin.Vec8R := fun s =>
    ContinuousDerivationExponential.flow (-coordEnd contactEulerElement.1) s
      (InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
        (axialCartanFlow contactEulerWeight.1 s Z))
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hax : HasStrictDerivAt
        (fun r : ℝ => InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
          (axialCartanFlow contactEulerWeight.1 r Z))
        (coordEnd contactEulerElement.1
          (InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
            (axialCartanFlow contactEulerWeight.1 s Z))) s := by
      have hcoord : ∀ r : ℝ,
          InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
              (axialCartanFlow contactEulerWeight.1 r Z) =
            ![Z.a, Z.x 0, Real.exp r * Z.x 1, Real.exp (-r) * Z.x 2,
              Z.y 0, Real.exp (-r) * Z.y 1, Real.exp r * Z.y 2, Z.b] := by
        intro r
        ext i
        fin_cases i <;>
          simp [InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE,
            axialCartanFlow, contactEulerWeight]
      have hd0 : HasStrictDerivAt (fun _ : ℝ => Z.a) 0 s := hasStrictDerivAt_const s Z.a
      have hd1 : HasStrictDerivAt (fun _ : ℝ => Z.b) 0 s := hasStrictDerivAt_const s Z.b
      have hd2 : HasStrictDerivAt (fun _ : ℝ => Z.x 0) 0 s := hasStrictDerivAt_const s (Z.x 0)
      have hd3 : HasStrictDerivAt (fun r : ℝ => Real.exp r * Z.x 1) (Real.exp s * Z.x 1) s := by
        simpa using (Real.hasStrictDerivAt_exp s).mul_const (Z.x 1)
      have hd4 : HasStrictDerivAt (fun r : ℝ => Real.exp (-r) * Z.x 2) (-(Real.exp (-s) * Z.x 2)) s := by
        have hneg := (hasStrictDerivAt_id s).neg
        have hexp := (Real.hasStrictDerivAt_exp (-s)).comp s hneg
        simpa [_root_.neg_mul] using hexp.mul_const (Z.x 2)
      have hd5 : HasStrictDerivAt (fun _ : ℝ => Z.y 0) 0 s := hasStrictDerivAt_const s (Z.y 0)
      have hd6 : HasStrictDerivAt (fun r : ℝ => Real.exp (-r) * Z.y 1) (-(Real.exp (-s) * Z.y 1)) s := by
        have hneg := (hasStrictDerivAt_id s).neg
        have hexp := (Real.hasStrictDerivAt_exp (-s)).comp s hneg
        simpa [_root_.neg_mul] using hexp.mul_const (Z.y 1)
      have hd7 : HasStrictDerivAt (fun r : ℝ => Real.exp r * Z.y 2) (Real.exp s * Z.y 2) s := by
        simpa using (Real.hasStrictDerivAt_exp s).mul_const (Z.y 2)
      have hpi : HasStrictDerivAt
          (fun r : ℝ => ![Z.a, Z.x 0, Real.exp r * Z.x 1, Real.exp (-r) * Z.x 2,
            Z.y 0, Real.exp (-r) * Z.y 1, Real.exp r * Z.y 2, Z.b])
          ![0, 0, Real.exp s * Z.x 1, -(Real.exp (-s) * Z.x 2),
            0, -(Real.exp (-s) * Z.y 1), Real.exp s * Z.y 2, 0] s := by
        rw [hasStrictDerivAt_pi]
        intro i
        fin_cases i
        · exact hd0
        · exact hd2
        · exact hd3
        · exact hd4
        · exact hd5
        · exact hd6
        · exact hd7
        · exact hd1
      have heq : (fun r => InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
            (axialCartanFlow contactEulerWeight.1 r Z)) =
          (fun r => ![Z.a, Z.x 0, Real.exp r * Z.x 1, Real.exp (-r) * Z.x 2,
            Z.y 0, Real.exp (-r) * Z.y 1, Real.exp r * Z.y 2, Z.b]) := funext hcoord
      rw [heq]
      convert hpi using 1
      rw [coordEnd_apply_coordLE]
      have hce_apply : contactEulerElement.1 (axialCartanFlow contactEulerWeight.1 s Z) =
          { a := 0
            b := 0
            x := ![0, Real.exp s * Z.x 1, -(Real.exp (-s) * Z.x 2)]
            y := ![0, -(Real.exp (-s) * Z.y 1), Real.exp s * Z.y 2] } := by
        apply ZornMatrix.ext
        · rfl
        · rfl
        · funext j; fin_cases j <;>
            change contactEulerWeight.1 _ * (axialCartanFlow contactEulerWeight.1 s Z).x _ = _ <;>
            simp [axialCartanFlow, contactEulerWeight]
        · funext j; fin_cases j <;>
            change -(contactEulerWeight.1 _) * (axialCartanFlow contactEulerWeight.1 s Z).y _ = _ <;>
            simp [axialCartanFlow, contactEulerWeight]
      rw [hce_apply]
      ext i
      fin_cases i <;> rfl
    have hback := ContinuousDerivationExponential.hasStrictDerivAt_flow_right
      (-coordEnd contactEulerElement.1) s
    let evalOp : (InfoGeometry.Algebra.FiniteSpin.Vec8R →L[ℝ] InfoGeometry.Algebra.FiniteSpin.Vec8R) →L[ℝ]
        InfoGeometry.Algebra.FiniteSpin.Vec8R →L[ℝ] InfoGeometry.Algebra.FiniteSpin.Vec8R :=
      (ContinuousLinearMap.apply ℝ InfoGeometry.Algebra.FiniteSpin.Vec8R).flip
    have h := evalOp.hasStrictDerivAt_of_bilinear hback hax
    have hz : evalOp (ContinuousDerivationExponential.flow (-coordEnd contactEulerElement.1) s)
        (coordEnd contactEulerElement.1
          (InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
            (axialCartanFlow contactEulerWeight.1 s Z))) +
      evalOp (ContinuousDerivationExponential.flow (-coordEnd contactEulerElement.1) s *
        (-coordEnd contactEulerElement.1))
        (InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
          (axialCartanFlow contactEulerWeight.1 s Z)) = 0 := by
      dsimp only [evalOp]
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, map_neg, add_neg_cancel]
    have h' : HasStrictDerivAt g 0 s := by
      change HasStrictDerivAt (fun r => evalOp
        (ContinuousDerivationExponential.flow (-coordEnd contactEulerElement.1) r)
        (InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE
          (axialCartanFlow contactEulerWeight.1 r Z))) 0 s
      rw [← hz]
      exact h
    exact h'.hasDerivAt
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0
  have hg0 : g 0 = InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE Z := by
    simp [g, axialCartanFlow_zero]
  rw [hg0] at hconst
  apply InfoGeometry.OperatorAlgebra.SplitOctonionPseudoReal.coordLE.injective
  rw [coordLE_zornFlowLinearEquiv]
  have happly := congrArg
    (fun v => ContinuousDerivationExponential.flow (coordEnd contactEulerElement.1) t v) hconst
  dsimp [g] at happly
  rw [ContinuousDerivationExponential.flow_apply_flow_neg] at happly
  exact happly.symm

/-- **Kantor–Tanaka Quintic Identity**: on the entire 14-dimensional derivation algebra
`Der = canonicalZornDerivations`, `ad(contactEulerElement)` satisfies
`adZ^5 - 5 adZ^3 + 4 adZ = 0`, matching `FiveGradedLieSuperalgebra.quintic_polynomial_factorization`. -/
theorem adContactEuler_quintic_apply (D : Der) :
    (adContactEuler ^ 5) D - (5 : ℝ) • (adContactEuler ^ 3) D + (4 : ℝ) • adContactEuler D = 0 := by
  have hbase (j : Fin 14) :
      (adContactEuler ^ 5) (rootDerivation j) - (5 : ℝ) • (adContactEuler ^ 3) (rootDerivation j) +
        (4 : ℝ) • adContactEuler (rootDerivation j) = 0 := by
    have had : adContactEuler (rootDerivation j) =
        (contactGradeIndex j : ℝ) • rootDerivation j :=
      ad_contactEulerElement_rootDerivation j
    have hpow : ∀ n : ℕ, (adContactEuler ^ n) (rootDerivation j) =
        ((contactGradeIndex j : ℝ) ^ n) • rootDerivation j := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, had, smul_smul, ← pow_succ]
    rw [hpow 5, hpow 3, had]
    have hpoly : ((contactGradeIndex j : ℝ) ^ 5 - 5 * (contactGradeIndex j : ℝ) ^ 3 +
        4 * (contactGradeIndex j : ℝ)) = 0 := by
      rw [← InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.quintic_polynomial_factorization]
      fin_cases j <;> norm_num [contactGradeIndex]
    calc
      ((contactGradeIndex j : ℝ) ^ 5) • rootDerivation j -
          (5 : ℝ) • ((contactGradeIndex j : ℝ) ^ 3) • rootDerivation j +
          (4 : ℝ) • (contactGradeIndex j : ℝ) • rootDerivation j =
        ((contactGradeIndex j : ℝ) ^ 5 - 5 * (contactGradeIndex j : ℝ) ^ 3 +
          4 * (contactGradeIndex j : ℝ)) • rootDerivation j := by module
      _ = 0 := by rw [hpoly, _root_.zero_smul]
  rw [rootDerivation_decomp D]
  simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := congrArg (fun X : Der => (canonicalParameterLinearEquiv.symm D) j • X) (hbase j)
  rw [smul_add, smul_sub, smul_zero, smul_comm _ (5 : ℝ), smul_comm _ (4 : ℝ)] at hj
  exact hj

theorem adContactEuler_quintic_identity :
    adContactEuler ^ 5 - (5 : ℝ) • adContactEuler ^ 3 + (4 : ℝ) • adContactEuler = 0 := by
  apply LinearMap.ext
  intro D
  simpa using adContactEuler_quintic_apply D

/-- **Killing-form orthogonality across contact grades**: for `X ∈ g_i` and `Y ∈ g_j`
with `i + j ≠ 0`, `trace(ad X ∘ₗ ad Y) = 0` (and `killingForm ℝ Der X Y = 0`). -/
theorem g22_killing_orthogonal_of_grade_sum_ne_zero {i j : ℤ} (hij : i + j ≠ 0)
    {X Y : Der} (hX : X ∈ g22GradeSubmodule i) (hY : Y ∈ g22GradeSubmodule j) :
    LinearMap.trace ℝ Der (LieAlgebra.ad ℝ Der X ∘ₗ LieAlgebra.ad ℝ Der Y) = 0 := by
  have h1 : killingForm ℝ Der ⁅contactEulerElement, X⁆ Y =
      -killingForm ℝ Der X ⁅contactEulerElement, Y⁆ :=
    LieModule.traceForm_apply_lie_apply' ℝ Der Der contactEulerElement X Y
  rw [mem_g22GradeSubmodule_iff] at hX hY
  rw [hX, hY, map_smul, LinearMap.smul_apply, map_smul] at h1
  have hsum : ((i : ℝ) + (j : ℝ)) * killingForm ℝ Der X Y = 0 := by
    change (i : ℝ) * killingForm ℝ Der X Y = -((j : ℝ) * killingForm ℝ Der X Y) at h1
    linarith
  have hne : (i : ℝ) + (j : ℝ) ≠ 0 := by
    intro h0
    apply hij
    exact Int.cast_injective (by simpa using h0)
  have hkf : killingForm ℝ Der X Y = 0 := (mul_eq_zero.mp hsum).resolve_left hne
  simpa [killingForm_apply_apply] using hkf

/-! ## Section 5: Cross-Module Bridges (`O55ContactFiveGrading`, `FiveGradedLieSuperalgebra`, `SplitOctonionDoubleKreinSheetBridge`) -/

/-- Structural bridge between the `|2|` contact 5-grading of $\mathfrak{g}_{2(2)}$ and
the `|2|` contact 5-grading of $\mathfrak{so}(5,5)$ (`O55ContactFiveGrading`). -/
theorem g22_o55_contact_five_grading_bridge :
    (contactEulerElement ∈ g22GradeSubmodule 0 ∧
      InfoGeometry.Orthogonal.O55Contact.contactEuler ∈
        InfoGeometry.Orthogonal.O55Contact.realContactGradeSpace 0) ∧
    (∀ (i j : ℤ) (X Y : Der),
      X ∈ g22GradeSubmodule i → Y ∈ g22GradeSubmodule j →
        ⁅X, Y⁆ ∈ g22GradeSubmodule (i + j)) ∧
    (∀ (i j : ℤ) (A B : InfoGeometry.Orthogonal.O55Contact.O55Lie),
      A ∈ InfoGeometry.Orthogonal.O55Contact.realContactGradeSpace i →
        B ∈ InfoGeometry.Orthogonal.O55Contact.realContactGradeSpace j →
        ⁅A, B⁆ ∈ InfoGeometry.Orthogonal.O55Contact.realContactGradeSpace (i + j)) ∧
    (adContactEuler ^ 5 - (5 : ℝ) • adContactEuler ^ 3 + (4 : ℝ) • adContactEuler = 0) :=
  ⟨⟨contactEulerElement_mem_gradeZero,
    InfoGeometry.Orthogonal.O55Contact.contactEuler_mem_grade_zero⟩,
   fun _ _ _ _ hX hY => lie_mem_g22GradeSubmodule_add hX hY,
   fun _ _ _ _ hA hB => InfoGeometry.Orthogonal.O55Contact.contactGradeBracket hA hB,
   adContactEuler_quintic_identity⟩

/-- Bridge between the Kantor–Tanaka quintic identity on `Der` and the concrete `3 × 3`
matrix model in `FiveGradedLieSuperalgebra`. -/
theorem g22_quintic_superalgebra_bridge (D : Der) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ((adContactEuler ^ 5) D - (5 : ℝ) • (adContactEuler ^ 3) D +
      (4 : ℝ) • adContactEuler D = 0) ∧
    (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH
      (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH
        (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH
          (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH
            (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH X)))) -
      5 • InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH
        (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH
          (InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH X)) +
      4 • InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH X = 0) :=
  ⟨adContactEuler_quintic_apply D,
   InfoGeometry.SuperGrassmannian.FiveGradedLieSuperalgebra.adH_quintic_identity X⟩

/-- Linear equivalence from `MajoranaSplitOctonions.SplitOctonion ℝ`
(the carrier of `SplitOctonionDoubleKreinSheetBridge`) to `CZ = ZornMatrix ℝ`. -/
def majoranaSplitOctonionToZorn :
    InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion ℝ ≃ CZ where
  toFun X :=
    { a := X.a
      b := X.b
      x := ![X.u.x1, X.u.x2, X.u.x3]
      y := ![X.v.x1, X.v.x2, X.v.x3] }
  invFun Z :=
    { a := Z.a
      u := ⟨Z.x 0, Z.x 1, Z.x 2⟩
      v := ⟨Z.y 0, Z.y 1, Z.y 2⟩
      b := Z.b }
  left_inv X := by
    rcases X with ⟨a, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩, b⟩
    rfl
  right_inv Z := by
    apply ZornMatrix.ext
    · rfl
    · rfl
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl

theorem majoranaSplitOctonionToZorn_mul
    (X Y : InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion ℝ) :
    majoranaSplitOctonionToZorn
        (InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.mul X Y) =
      majoranaSplitOctonionToZorn X * majoranaSplitOctonionToZorn Y := by
  apply ZornMatrix.ext
  · simp [majoranaSplitOctonionToZorn,
      InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.mul,
      InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.dot,
      ZornMatrix.mul, ZornMatrix.dot]
  · simp [majoranaSplitOctonionToZorn,
      InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.mul,
      InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.dot,
      ZornMatrix.mul, ZornMatrix.dot]
  · funext i
    fin_cases i <;>
      simp [majoranaSplitOctonionToZorn,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.mul,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.sub,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.add,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.smul,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.cross,
        ZornMatrix.mul, ZornMatrix.cross] <;>
      ring
  · funext i
    fin_cases i <;>
      simp [majoranaSplitOctonionToZorn,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.mul,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.add,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.smul,
        InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.cross,
        ZornMatrix.mul, ZornMatrix.cross] <;>
      ring

theorem majoranaSplitOctonionToZorn_intervalNorm
    (X : InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion ℝ) :
    ZornMatrix.detZ (majoranaSplitOctonionToZorn X) =
      InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.intervalNorm X := by
  simp [majoranaSplitOctonionToZorn, ZornMatrix.detZ,
    InfoGeometry.Superalgebra.MajoranaSplitOctonions.SplitOctonion.intervalNorm,
    InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3.dot, ZornMatrix.dot]

/-- The positive chiral Zorn sheet submodule `{Z : CZ | Z.a = 0 ∧ Z.b = 0 ∧ Z.y = 0}`. -/
def zornSheetPlusSubmodule : Submodule ℝ CZ where
  carrier := {Z | Z.a = 0 ∧ Z.b = 0 ∧ Z.y = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨haX, hbX, hyX⟩ ⟨haY, hbY, hyY⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [haX, haY]
    · simp [hbX, hbY]
    · funext i; simp [hyX, hyY]
  smul_mem' := by
    rintro r X ⟨haX, hbX, hyX⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [haX]
    · simp [hbX]
    · funext i; simp [hyX]

/-- The negative chiral Zorn sheet submodule `{Z : CZ | Z.a = 0 ∧ Z.b = 0 ∧ Z.x = 0}`. -/
def zornSheetMinusSubmodule : Submodule ℝ CZ where
  carrier := {Z | Z.a = 0 ∧ Z.b = 0 ∧ Z.x = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨haX, hbX, hxX⟩ ⟨haY, hbY, hxY⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [haX, haY]
    · simp [hbX, hbY]
    · funext i; simp [hxX, hxY]
  smul_mem' := by
    rintro r X ⟨haX, hbX, hxX⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [haX]
    · simp [hbX]
    · funext i; simp [hxX]

theorem sheetPlus_mem_zornSheetPlusSubmodule
    (u : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    majoranaSplitOctonionToZorn
        (InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetPlus u) ∈
      zornSheetPlusSubmodule := by
  refine ⟨rfl, rfl, ?_⟩
  funext i
  fin_cases i <;> rfl

theorem sheetMinus_mem_zornSheetMinusSubmodule
    (v : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    majoranaSplitOctonionToZorn
        (InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetMinus v) ∈
      zornSheetMinusSubmodule := by
  refine ⟨rfl, rfl, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- Infinitesimal invariance of `zornSheetPlusSubmodule` under `contactEulerElement`. -/
theorem contactEulerElement_preserves_sheetPlus {Z : CZ} (hZ : Z ∈ zornSheetPlusSubmodule) :
    contactEulerElement.1 Z ∈ zornSheetPlusSubmodule := by
  rcases hZ with ⟨ha, hb, hy⟩
  refine ⟨rfl, rfl, ?_⟩
  funext i
  change -(contactEulerWeight.1 i) * Z.y i = 0
  simp [hy]

/-- Infinitesimal invariance of `zornSheetMinusSubmodule` under `contactEulerElement`. -/
theorem contactEulerElement_preserves_sheetMinus {Z : CZ} (hZ : Z ∈ zornSheetMinusSubmodule) :
    contactEulerElement.1 Z ∈ zornSheetMinusSubmodule := by
  rcases hZ with ⟨ha, hb, hx⟩
  refine ⟨rfl, rfl, ?_⟩
  funext i
  change contactEulerWeight.1 i * Z.x i = 0
  simp [hx]

/-- Finite Euler flow invariance of `zornSheetPlusSubmodule` and `zornSheetMinusSubmodule`,
and direct covariance of `SplitOctonionDoubleKreinSheetBridge.sheetPlus` / `sheetMinus`. -/
theorem zornFlowRealAut_contactEuler_preserves_sheetPlus (t : ℝ)
    {Z : CZ} (hZ : Z ∈ zornSheetPlusSubmodule) :
    ((zornFlowRealAut contactEulerElement t :
      InfoGeometry.Canonical.RealSplitOctonionAut) :
      InfoGeometry.Canonical.SplitOctonionAutCandidate ℝ) Z ∈ zornSheetPlusSubmodule := by
  rw [zornFlowRealAut_apply, zornFlowLinearEquiv_contactEuler]
  rcases hZ with ⟨ha, hb, hy⟩
  refine ⟨ha, hb, ?_⟩
  funext i
  simp [axialCartanFlow, hy]

theorem zornFlowRealAut_contactEuler_preserves_sheetMinus (t : ℝ)
    {Z : CZ} (hZ : Z ∈ zornSheetMinusSubmodule) :
    ((zornFlowRealAut contactEulerElement t :
      InfoGeometry.Canonical.RealSplitOctonionAut) :
      InfoGeometry.Canonical.SplitOctonionAutCandidate ℝ) Z ∈ zornSheetMinusSubmodule := by
  rw [zornFlowRealAut_apply, zornFlowLinearEquiv_contactEuler]
  rcases hZ with ⟨ha, hb, hx⟩
  refine ⟨ha, hb, ?_⟩
  funext i
  simp [axialCartanFlow, hx]

theorem zornFlowRealAut_contactEuler_on_krein_sheets (t : ℝ)
    (u v : InfoGeometry.Superalgebra.MajoranaSplitOctonions.Vec3 ℝ) :
    ((zornFlowRealAut contactEulerElement t :
      InfoGeometry.Canonical.RealSplitOctonionAut) :
      InfoGeometry.Canonical.SplitOctonionAutCandidate ℝ)
        (majoranaSplitOctonionToZorn
          (InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetPlus u)) =
      majoranaSplitOctonionToZorn
        (InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetPlus
          ⟨u.x1, Real.exp t * u.x2, Real.exp (-t) * u.x3⟩) ∧
    ((zornFlowRealAut contactEulerElement t :
      InfoGeometry.Canonical.RealSplitOctonionAut) :
      InfoGeometry.Canonical.SplitOctonionAutCandidate ℝ)
        (majoranaSplitOctonionToZorn
          (InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetMinus v)) =
      majoranaSplitOctonionToZorn
        (InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetMinus
          ⟨v.x1, Real.exp (-t) * v.x2, Real.exp t * v.x3⟩) := by
  constructor
  · rw [zornFlowRealAut_apply, zornFlowLinearEquiv_contactEuler]
    apply ZornMatrix.ext
    · rfl
    · rfl
    · funext i
      fin_cases i <;>
        simp [axialCartanFlow, contactEulerWeight, majoranaSplitOctonionToZorn,
          InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetPlus]
    · funext i
      fin_cases i <;>
        simp [axialCartanFlow, contactEulerWeight, majoranaSplitOctonionToZorn,
          InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetPlus]
  · rw [zornFlowRealAut_apply, zornFlowLinearEquiv_contactEuler]
    apply ZornMatrix.ext
    · rfl
    · rfl
    · funext i
      fin_cases i <;>
        simp [axialCartanFlow, contactEulerWeight, majoranaSplitOctonionToZorn,
          InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetMinus]
    · funext i
      fin_cases i <;>
        simp [axialCartanFlow, contactEulerWeight, majoranaSplitOctonionToZorn,
          InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge.sheetMinus]

end InfoGeometry.Lie.G22StabilizerHorizonBridge

end noncomputable section
