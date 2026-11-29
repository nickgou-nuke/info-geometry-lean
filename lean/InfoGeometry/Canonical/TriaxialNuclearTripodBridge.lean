/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.AnharmonicField
import InfoGeometry.Projective.ThreePointLogarithmicForms
import Mathlib.Data.ZMod.Basic

/-!
# Affine inertia-gap coordinates and axis relabeling

The three finite labels are embedded into the existing homogeneous four-point
cross-ratio with the fourth point at infinity. The native symmetric-group
action comes from the generic anharmonic owner. The midpoint statements concern
equal affine gaps; they do not characterize a nuclear deformation parameter.

Ray's readout is stated separately for rotational constants. Its evaluation on
inverse moments differs from the affine inertia-gap readout.
-/

noncomputable section

namespace InfoGeometry.Canonical.TriaxialNuclearTripodBridge

open InfoGeometry.Projective.ThreePointLogarithmicForms
open InfoGeometry.Projective.Quadrics.PluckerKlein
open InfoGeometry.Geometry.AnharmonicField

variable {K : Type*} [Field K]

/-- The existing four-point coordinate with the fourth homogeneous column at infinity. -/
def triaxialCrossRatio (a b c : K) : K :=
  homogeneousCrossRatio ![a, b, c, 1] ![1, 1, 1, 0]

theorem triaxialCrossRatio_eq (a b c : K) :
    triaxialCrossRatio a b c = (b - a) / (c - a) := by
  unfold triaxialCrossRatio homogeneousCrossRatio
  have h01 : pluckerCoord ![a, b, c, 1] ![1, 1, 1, 0] 0 1 = a - b := by
    simp [pluckerCoord]
  have h23 : pluckerCoord ![a, b, c, 1] ![1, 1, 1, 0] 2 3 = -1 := by
    simp [pluckerCoord]
  have h02 : pluckerCoord ![a, b, c, 1] ![1, 1, 1, 0] 0 2 = a - c := by
    simp [pluckerCoord]
  have h13 : pluckerCoord ![a, b, c, 1] ![1, 1, 1, 0] 1 3 = -1 := by
    simp [pluckerCoord]
  rw [h01, h23, h02, h13]
  congr 1 <;> ring

/-- The affine gap readout uses moments as labels, without inverting them. -/
def inertiaGapAsymmetry (a b c : K) : K := (2 * b - a - c) / (c - a)

/-- Ray's algebraic readout takes rotational constants, ordered by convention as A,B,C. -/
def rayAsymmetryParam (A B C : K) : K := (2 * B - A - C) / (A - C)

theorem inertiaGapAsymmetry_eq (a b c : K) (hca : c - a ≠ 0) :
    inertiaGapAsymmetry a b c = 2 * triaxialCrossRatio a b c - 1 := by
  rw [triaxialCrossRatio_eq]
  unfold inertiaGapAsymmetry
  field_simp [hca]
  ring

theorem inertiaGapAsymmetry_zero_iff (a b c : K) (hca : c - a ≠ 0) :
    inertiaGapAsymmetry a b c = 0 ↔ 2 * b = a + c := by
  unfold inertiaGapAsymmetry
  rw [div_eq_zero_iff, or_iff_left hca]
  constructor <;> intro h <;> linear_combination h

theorem triaxialCrossRatio_half_iff (a b c : K)
    (hca : c - a ≠ 0) (h2 : (2 : K) ≠ 0) :
    triaxialCrossRatio a b c = 1 / 2 ↔ inertiaGapAsymmetry a b c = 0 := by
  rw [inertiaGapAsymmetry_eq a b c hca, sub_eq_zero, eq_div_iff h2]
  rw [mul_comm (triaxialCrossRatio a b c) (2 : K)]

theorem triaxialCrossRatio_mem (a b c : K)
    (hca : c - a ≠ 0) (hba : b - a ≠ 0) (hcb : c - b ≠ 0) :
    triaxialCrossRatio a b c ≠ 0 ∧ triaxialCrossRatio a b c ≠ 1 := by
  rw [triaxialCrossRatio_eq]
  refine ⟨div_ne_zero hba hca, ?_⟩
  intro h
  have h' := (div_eq_iff hca).mp h
  apply hcb
  linear_combination -h'

theorem triaxialCrossRatio_swap_outer (a b c : K) (hca : c - a ≠ 0) :
    triaxialCrossRatio c b a = 1 - triaxialCrossRatio a b c := by
  simp only [triaxialCrossRatio_eq]
  have hac : a - c ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hca))
  field_simp [hca, hac]
  ring

theorem triaxialCrossRatio_swap_last (a b c : K) :
    triaxialCrossRatio a c b = (triaxialCrossRatio a b c)⁻¹ := by
  simp only [triaxialCrossRatio_eq, inv_div]

theorem triaxialCrossRatio_cycle (a b c : K)
    (hca : c - a ≠ 0) (hba : b - a ≠ 0) :
    triaxialCrossRatio b c a =
      (triaxialCrossRatio a b c - 1) / triaxialCrossRatio a b c := by
  simp only [triaxialCrossRatio_eq]
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hba))
  field_simp [hca, hba, hab]
  ring

/-- All six axis reorderings, together with the domain needed by the group action. -/
theorem triaxialCrossRatio_permutations (a b c : K)
    (hca : c - a ≠ 0) (hba : b - a ≠ 0) (hcb : c - b ≠ 0) :
    let z := triaxialCrossRatio a b c
    (z ≠ 0 ∧ z ≠ 1) ∧
      triaxialCrossRatio a b c = z ∧
      triaxialCrossRatio c b a = 1 - z ∧
      triaxialCrossRatio a c b = z⁻¹ ∧
      triaxialCrossRatio b c a = (z - 1) / z ∧
      triaxialCrossRatio c a b = (1 - z)⁻¹ ∧
      triaxialCrossRatio b a c = z / (z - 1) := by
  dsimp
  refine ⟨triaxialCrossRatio_mem a b c hca hba hcb, rfl,
    triaxialCrossRatio_swap_outer a b c hca,
    triaxialCrossRatio_swap_last a b c,
    triaxialCrossRatio_cycle a b c hca hba, ?_, ?_⟩
  · rw [triaxialCrossRatio_swap_last c b a, triaxialCrossRatio_swap_outer a b c hca]
  · rw [triaxialCrossRatio_swap_last b c a, triaxialCrossRatio_cycle a b c hca hba,
      inv_div]

/-- Relabeling an arbitrary nondegenerate triple agrees with the native S3 action. -/
theorem triaxialCrossRatio_axisAction (v : Fin 3 → K) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin 3)) :
    triaxialCrossRatio (v (σ⁻¹ 0)) (v (σ⁻¹ 1)) (v (σ⁻¹ 2)) =
      (axisAction σ (coordinatePoint v hv)).1 := by
  rw [triaxialCrossRatio_eq]
  exact congrArg Subtype.val (coordinatePoint_reindex v hv σ)

/-- The supplied numerical example has equal affine gaps. -/
theorem equal_gap_2_5_8 :
    triaxialCrossRatio (2 : ℝ) 5 8 = 1 / 2 ∧
      inertiaGapAsymmetry (2 : ℝ) 5 8 = 0 ∧
      (8 : ℝ) - 5 = 3 ∧ (5 : ℝ) - 2 = 3 := by
  norm_num [triaxialCrossRatio_eq, inertiaGapAsymmetry]

/-- A non-midpoint triple refutes the duplicated sixth expression in the intake. -/
theorem swapped_first_two_counterexample :
    triaxialCrossRatio (2 : ℚ) 0 3 = -2 ∧
      1 - (triaxialCrossRatio (0 : ℚ) 2 3)⁻¹ = -1 / 2 ∧
      triaxialCrossRatio (2 : ℚ) 0 3 ≠
        1 - (triaxialCrossRatio (0 : ℚ) 2 3)⁻¹ := by
  norm_num [triaxialCrossRatio_eq]

/-- Inverse moments give a different Ray readout from the raw affine gap. -/
theorem ray_inverse_moments_2_5_8 :
    rayAsymmetryParam ((2 : ℝ)⁻¹) (5⁻¹) (8⁻¹) = -3 / 5 ∧
      inertiaGapAsymmetry (2 : ℝ) 5 8 = 0 := by
  norm_num [rayAsymmetryParam, inertiaGapAsymmetry]

/-- The real midpoint has only three distinct coordinate values in its axis orbit. -/
theorem midpoint_axis_orbit :
    let z : Punctured ℝ := ⟨1 / 2, by norm_num⟩
    Set.range (fun σ : Equiv.Perm (Fin 3) => (axisAction σ z).1) =
      {(1 / 2 : ℝ), 2, -1} := by
  let z : Punctured ℝ := ⟨1 / 2, by norm_num⟩
  change Set.range (fun σ : Equiv.Perm (Fin 3) => (axisAction σ z).1) = _
  rw [axis_orbit_values]
  ext w
  norm_num [z]

section FiniteFieldBoundary

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Over the three-element field, every punctured coordinate is the same point. -/
theorem zmod_three_axisAction (σ : Equiv.Perm (Fin 3)) (z : Punctured (ZMod 3)) :
    axisAction σ z = z := by
  have h : ∀ a : ZMod 3, a ≠ 0 ∧ a ≠ 1 → a = 2 := by decide
  apply Subtype.ext
  exact (h _ (axisAction σ z).2).trans (h _ z.2).symm

/-- Faithfulness of the point action cannot be asserted over every field. -/
theorem zmod_three_axisPermHom_not_injective :
    ¬ Function.Injective (axisPermHom (K := ZMod 3)) := by
  intro h
  have he : axisPermHom (K := ZMod 3) (Equiv.swap (0 : Fin 3) 2) = axisPermHom 1 := by
    apply Equiv.ext
    intro z
    simp only [axisPermHom_apply, axisAction_one]
    exact zmod_three_axisAction _ z
  have hs : Equiv.swap (0 : Fin 3) 2 = 1 := h he
  have hb := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hs
  norm_num at hb

end FiniteFieldBoundary

end InfoGeometry.Canonical.TriaxialNuclearTripodBridge
