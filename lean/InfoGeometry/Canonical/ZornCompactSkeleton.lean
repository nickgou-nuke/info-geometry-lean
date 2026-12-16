/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.CompactZornLie

/-!
# The native compact slice as a linear subspace of Zorn

Reconstructed on 2026-12-15 from the preserved compact owners. The native
three-dimensional Lie carrier and the nonassociative Zorn product retain
their existing owners. This file bundles their actual inclusion, identifies
its image and proves closure of that image under the Zorn commutator.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCompact

open InfoGeometry.Algebra
open InfoGeometry.Lie.CompactZorn

/-- The imaginary quaternion inclusion, now bundled as a real linear map. -/
def imaginaryEmbedding : Compact →ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun := imaginaryZorn
  map_add' x y := by
    apply ZornVectorMatrix.ext
    · change (0 : ℝ) = 0 + 0
      simp
    · rfl
    · change -(x + y) = -x + -y
      exact neg_add x y
    · change (0 : ℝ) = 0 + 0
      simp
  map_smul' r x := by
    apply ZornVectorMatrix.ext
    · change (0 : ℝ) = r * 0
      simp
    · rfl
    · change -(r • x) = r • (-x)
      exact (smul_neg r x).symm
    · change (0 : ℝ) = r * 0
      simp

@[simp] theorem imaginaryEmbedding_apply (x : Compact) :
    imaginaryEmbedding x = imaginaryZorn x := rfl

theorem imaginaryEmbedding_injective : Function.Injective imaginaryEmbedding :=
  imaginaryZorn_injective

/-- All constraints defining the actual three-dimensional image. -/
theorem imaginaryEmbedding_range :
    Set.range imaginaryEmbedding =
      {X : ZornVectorMatrix ℝ | X.a = 0 ∧ X.b = 0 ∧ X.w = -X.v} := by
  ext X
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨ha, hb, hw⟩
    refine ⟨coordinates.symm X.v, ?_⟩
    apply ZornVectorMatrix.ext
    · exact ha.symm
    · rfl
    · exact hw.symm
    · exact hb.symm

/-- Closure uses the actual Zorn multiplication, not a second bracket on
the whole eight-dimensional carrier. -/
theorem commutator_mem_imaginary_range {X Y : ZornVectorMatrix ℝ}
    (hX : X ∈ LinearMap.range imaginaryEmbedding)
    (hY : Y ∈ LinearMap.range imaginaryEmbedding) :
    ZornVectorMatrix.commutator X Y ∈ LinearMap.range imaginaryEmbedding := by
  rcases hX with ⟨x, rfl⟩
  rcases hY with ⟨y, rfl⟩
  exact ⟨⁅x, y⁆, imaginaryZorn_bracket x y⟩

/-- Compatibility remains valid for nested commutators. -/
theorem imaginaryEmbedding_nested_bracket (x y z : Compact) :
    imaginaryEmbedding ⁅x, ⁅y, z⁆⁆ =
      ZornVectorMatrix.commutator (imaginaryEmbedding x)
        (ZornVectorMatrix.commutator (imaginaryEmbedding y) (imaginaryEmbedding z)) := by
  simp only [imaginaryEmbedding_apply, imaginaryZorn_bracket]

/-- The chirality axis is a concrete witness that this image is proper. -/
theorem chirality_not_mem_imaginary_range :
    ZornVectorMatrix.diagonal (1 : ℝ) (-1) ∉ LinearMap.range imaginaryEmbedding := by
  rintro ⟨x, h⟩
  have ha := congrArg ZornVectorMatrix.a h
  norm_num [imaginaryEmbedding, imaginaryZorn, ZornVectorMatrix.offDiagonal,
    ZornVectorMatrix.diagonal] at ha

end InfoGeometry.Canonical.ZornCompact
