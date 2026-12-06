/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.FiniteFrameMultipliers
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

/-!
# Real finite-frame volume and transport by actual operators

The volume of a finite vector family is the native norm determinant of its
existing synthesis operator. Its square is the determinant of the actual Gram
matrix, and it is positive exactly when the family is linearly independent.

An arbitrary continuous linear map changes this volume by its norm determinant
on the synthesis range. The range is proved to be the span of the family. For
as many vectors as the finite dimension of the source, this factor is the
norm determinant on the full source, including the degenerate-family case.
The logarithmic composition law retains explicit nondegeneracy hypotheses.

All carriers and operators are real. No diagonalization or commutativity of
operators is assumed. These are finite Hilbert-space volume identities; they
do not construct an integral lattice, denominator index, arithmetic height,
theta lift, or any of the arithmetic hypotheses of the GRH A/B/C argument.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.FiniteFrameVolume

open InfoGeometry.OperatorAlgebra.FiniteFrameMultipliers

variable {ι E F : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Euclidean volume of a real finite family, constructed from its synthesis map. -/
def frameVolume (φ : ι → E) : ℝ :=
  (synthesis (𝕜 := ℝ) φ).toLinearMap.normDet

omit [DecidableEq ι] in
/-- The native norm determinant makes frame volume nonnegative. -/
theorem frameVolume_nonneg (φ : ι → E) : 0 ≤ frameVolume φ :=
  LinearMap.normDet_nonneg _

omit [DecidableEq ι] in
/-- Synthesis has exactly the span of the given vectors as its range. -/
theorem range_synthesis_eq_span (φ : ι → E) :
    (synthesis (𝕜 := ℝ) φ).toLinearMap.range =
      Submodule.span ℝ (Set.range φ) := by
  apply le_antisymm
  · rintro x ⟨c, rfl⟩
    change synthesis (𝕜 := ℝ) φ c ∈ Submodule.span ℝ (Set.range φ)
    rw [synthesis_apply]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact ⟨EuclideanSpace.basisFun ι ℝ i, synthesis_basis φ i⟩

/-- Volume squared equals the determinant of the full Gram matrix. -/
theorem frameVolume_sq_eq_det_gram (φ : ι → E) :
    frameVolume φ ^ 2 = (Matrix.gram ℝ φ).det := by
  have h := (synthesis (𝕜 := ℝ) φ).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun ι ℝ)
  change frameVolume φ ^ 2 =
    (Matrix.gram ℝ
      (fun i => synthesis (𝕜 := ℝ) φ (EuclideanSpace.basisFun ι ℝ i))).det at h
  simpa only [synthesis_basis] using h

/-- The norm-determinant definition agrees with the nonnegative square root. -/
theorem frameVolume_eq_sqrt_det_gram (φ : ι → E) :
    frameVolume φ = Real.sqrt (Matrix.gram ℝ φ).det := by
  rw [← frameVolume_sq_eq_det_gram, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (frameVolume_nonneg φ)]

/-- Nonzero volume is equivalent to independence of the actual vectors. -/
theorem frameVolume_ne_zero_iff (φ : ι → E) :
    frameVolume φ ≠ 0 ↔ LinearIndependent ℝ φ := by
  constructor
  · intro hφ
    apply Matrix.linearIndependent_of_det_gram_ne_zero
    rw [← frameVolume_sq_eq_det_gram]
    exact pow_ne_zero _ hφ
  · intro hφ hzero
    have hdet := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hφ
    apply hdet
    rw [← frameVolume_sq_eq_det_gram, hzero, zero_pow (by decide : 2 ≠ 0)]

/-- Positive volume is equivalent to independence; empty families are allowed. -/
theorem frameVolume_pos_iff (φ : ι → E) :
    0 < frameVolume φ ↔ LinearIndependent ℝ φ := by
  constructor
  · intro hφ
    exact (frameVolume_ne_zero_iff φ).mp (ne_of_gt hφ)
  · intro hφ
    exact lt_of_le_of_ne (frameVolume_nonneg φ)
      (Ne.symm ((frameVolume_ne_zero_iff φ).mpr hφ))

omit [DecidableEq ι] in
/-- Applying an actual operator to the vectors composes their synthesis map. -/
theorem synthesis_map (T : E →L[ℝ] F) (φ : ι → E) :
    synthesis (𝕜 := ℝ) (T ∘ φ) = T.comp (synthesis (𝕜 := ℝ) φ) := by
  ext c
  simp [synthesis_apply, Function.comp_def, map_sum]

omit [DecidableEq ι] in
/-- The exact volume multiplier is the operator restricted to the family span.
The synthesis-range form avoids choosing any new basis of that subspace. -/
theorem frameVolume_map (T : E →L[ℝ] F) (φ : ι → E) :
    frameVolume (T ∘ φ) =
      (T.toLinearMap.domRestrict (synthesis (𝕜 := ℝ) φ).toLinearMap.range).normDet *
        frameVolume φ := by
  unfold frameVolume
  rw [synthesis_map, ContinuousLinearMap.toLinearMap_comp, LinearMap.normDet_comp]

omit [DecidableEq ι] in
/-- For a full-cardinality family, the multiplier is the full-source norm
determinant. No independence hypothesis is needed for this identity. -/
theorem frameVolume_map_of_card_eq_finrank [FiniteDimensional ℝ E]
    (T : E →L[ℝ] F) (φ : ι → E)
    (hcard : Fintype.card ι = Module.finrank ℝ E) :
    frameVolume (T ∘ φ) = T.toLinearMap.normDet * frameVolume φ := by
  unfold frameVolume
  rw [synthesis_map, ContinuousLinearMap.toLinearMap_comp]
  exact LinearMap.normDet_comp_of_finrank_eq _ _ (by simpa using hcard)

/-- Actual operator transport of the Gram determinant, with source dimension
equal to the number of vectors. -/
theorem det_gram_map_of_card_eq_finrank [FiniteDimensional ℝ E]
    (T : E →L[ℝ] F) (φ : ι → E)
    (hcard : Fintype.card ι = Module.finrank ℝ E) :
    (Matrix.gram ℝ (T ∘ φ)).det =
      T.toLinearMap.normDet ^ 2 * (Matrix.gram ℝ φ).det := by
  rw [← frameVolume_sq_eq_det_gram, frameVolume_map_of_card_eq_finrank T φ hcard,
    mul_pow, frameVolume_sq_eq_det_gram]

/-- Logarithmic frame volume. Its nondegenerate geometric interpretation uses
`frameVolume_pos_iff`; Lean's total logarithm also assigns a value at zero. -/
def logFrameVolume (φ : ι → E) : ℝ := Real.log (frameVolume φ)

/-- The logarithmic Gram determinant is twice the logarithmic volume. -/
theorem logFrameVolume_eq_half_log_det_gram (φ : ι → E) :
    logFrameVolume φ = (1 / 2 : ℝ) * Real.log (Matrix.gram ℝ φ).det := by
  rw [← frameVolume_sq_eq_det_gram, Real.log_pow]
  unfold logFrameVolume
  ring

/-- Log-volume adds under a full-dimensional injective operator when the
input family is independent. These hypotheses exclude logarithms of zero. -/
theorem logFrameVolume_map_of_card_eq_finrank [FiniteDimensional ℝ E]
    (T : E →L[ℝ] F) (φ : ι → E)
    (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hT : Function.Injective T) (hφ : LinearIndependent ℝ φ) :
    logFrameVolume (T ∘ φ) =
      Real.log T.toLinearMap.normDet + logFrameVolume φ := by
  have hTdet : T.toLinearMap.normDet ≠ 0 :=
    (T.toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr hT
  have hφdet : frameVolume φ ≠ 0 := (frameVolume_ne_zero_iff φ).mpr hφ
  unfold logFrameVolume
  rw [frameVolume_map_of_card_eq_finrank T φ hcard, Real.log_mul hTdet hφdet]

end InfoGeometry.OperatorAlgebra.FiniteFrameVolume

end
