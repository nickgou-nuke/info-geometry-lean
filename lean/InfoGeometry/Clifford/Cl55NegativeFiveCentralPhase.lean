/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55NegativeFiveEmbedding
import InfoGeometry.Clifford.Cl55GlobalSheetParaMetricBridge
set_option autoImplicit false

/-!
# A central complex phase in the actual negative Clifford image

The negative five-volume is central in the source Clifford algebra and in
its injectively embedded image. Its native image is `R_T`, which squares to
`-1` but is not central in the full `Cl55`. Centrality is extended from the
negative vector generators by native Clifford induction.
-/

noncomputable section

namespace InfoGeometry.Clifford.Cl55NegativeFiveCentralPhase

open Clifford55 Cl55NegativeFiveEmbedding Cl55GlobalSheetParaMetricBridge
open CliffordExtensiveRotorsAndBiquaternions

/-- Every vector in the negative coordinate subspace commutes with `R_T`. -/
theorem R_T_commutes_negative_vector (v : Fin 5 → ℝ) :
    Commute R_T (ι55 (0, v)) := by
  have hsheet : globalSheetReflection (0, v) = -(0, v) := by
    apply Prod.ext <;> simp [globalSheetReflection]
  change R_T * ι55 (0, v) = ι55 (0, v) * R_T
  simpa only [hsheet, map_neg, neg_neg] using
    R_T_vector_intertwining (0, v)

/-- Native Clifford induction extends the generator law to the entire image. -/
theorem R_T_commutes_negativeFive_image
    (x : CliffordAlgebra (cliffordNegSqForm ℝ 5)) :
    Commute R_T (negativeFiveCliffordMap x) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes r R_T).symm
  | ι v =>
      rw [negativeFiveCliffordMap_ι]
      exact R_T_commutes_negative_vector v
  | mul a b ha hb =>
      rw [map_mul]
      exact ha.mul_right hb
  | add a b ha hb =>
      rw [map_add]
      exact ha.add_right hb

/-- The phase belongs to the actual injective Clifford image. -/
theorem R_T_mem_negativeFiveRange : R_T ∈ negativeFiveCliffordMap.range :=
  ⟨cGen ℝ 5 0 * cGen ℝ 5 1 * cGen ℝ 5 2 * cGen ℝ 5 3 * cGen ℝ 5 4,
    negativeFiveCliffordMap_volume⟩

/-- The existing negative volume, bundled in the concrete image subalgebra. -/
def negativeFivePhase : negativeFiveCliffordMap.range :=
  ⟨R_T, R_T_mem_negativeFiveRange⟩

/-- This complex phase is central in the embedded negative Clifford algebra. -/
theorem negativeFivePhase_mem_center :
    negativeFivePhase ∈ Subalgebra.center ℝ negativeFiveCliffordMap.range := by
  rw [Subalgebra.mem_center_iff]
  intro x
  apply Subtype.ext
  change (x : Cl55) * R_T = R_T * (x : Cl55)
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact (R_T_commutes_negativeFive_image y).eq.symm

/-- The square-minus-one identity holds inside that subalgebra itself. -/
theorem negativeFivePhase_sq :
    negativeFivePhase ^ 2 = (-1 : negativeFiveCliffordMap.range) := by
  apply Subtype.ext
  exact R_T_sq

/-- Injectivity reflects the same centrality to the native negative Clifford
source, without requiring a matrix classification. -/
theorem negativeFiveVolume_mem_center :
    (cGen ℝ 5 0 * cGen ℝ 5 1 * cGen ℝ 5 2 * cGen ℝ 5 3 * cGen ℝ 5 4) ∈
      Subalgebra.center ℝ (CliffordAlgebra (cliffordNegSqForm ℝ 5)) := by
  rw [Subalgebra.mem_center_iff]
  intro x
  apply negativeFiveCliffordMap_injective
  let vol := cGen ℝ 5 0 * cGen ℝ 5 1 * cGen ℝ 5 2 * cGen ℝ 5 3 * cGen ℝ 5 4
  change negativeFiveCliffordMap (x * vol) = negativeFiveCliffordMap (vol * x)
  calc
    negativeFiveCliffordMap (x * vol) =
        negativeFiveCliffordMap x * negativeFiveCliffordMap vol := map_mul _ _ _
    _ = negativeFiveCliffordMap x * R_T := by rw [negativeFiveCliffordMap_volume]
    _ = R_T * negativeFiveCliffordMap x :=
      (R_T_commutes_negativeFive_image x).eq.symm
    _ = negativeFiveCliffordMap vol * negativeFiveCliffordMap x := by
      rw [negativeFiveCliffordMap_volume]
    _ = negativeFiveCliffordMap (vol * x) := (map_mul _ _ _).symm

end InfoGeometry.Clifford.Cl55NegativeFiveCentralPhase
