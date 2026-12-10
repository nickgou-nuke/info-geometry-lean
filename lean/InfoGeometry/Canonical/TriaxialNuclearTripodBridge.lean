/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import InfoGeometry.Geometry.AnharmonicField
import InfoGeometry.Projective.ThreePointLogarithmicForms
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace InfoGeometry.Canonical.TriaxialNuclearTripodBridge

variable {K : Type*} [Field K]

/-- The triaxial cross-ratio parameter λ = (I₂ - I₁) / (I₃ - I₁). -/
def triaxialCrossRatio (I₁ I₂ I₃ : K) : K :=
  (I₂ - I₁) / (I₃ - I₁)

/-- Ray's asymmetry parameter κ = (2I₂ - I₁ - I₃) / (I₃ - I₁). -/
def raysAsymmetryParam (I₁ I₂ I₃ : K) : K :=
  (2 * I₂ - I₁ - I₃) / (I₃ - I₁)

/-- The product `λ(1-λ)` is the normalized product of the two adjacent
inertia gaps. This is the exact algebraic factor appearing in the intermediate
axis linear growth rate; no period or recurrence claim is used here. -/
theorem triaxialCrossRatio_mul_one_sub
    (I₁ I₂ I₃ : K) (h31 : I₃ - I₁ ≠ 0) :
    triaxialCrossRatio I₁ I₂ I₃ * (1 - triaxialCrossRatio I₁ I₂ I₃) =
      ((I₂ - I₁) * (I₃ - I₂)) / (I₃ - I₁) ^ 2 := by
  unfold triaxialCrossRatio
  field_simp [h31]
  ring

/-- Distinct first and second moments make the cross-ratio nonzero. -/
theorem triaxialCrossRatio_ne_zero
    (I₁ I₂ I₃ : K) (h21 : I₂ - I₁ ≠ 0) (h31 : I₃ - I₁ ≠ 0) :
    triaxialCrossRatio I₁ I₂ I₃ ≠ 0 := by
  unfold triaxialCrossRatio
  exact div_ne_zero h21 h31

/-- Distinct second and third moments keep the cross-ratio away from one. -/
theorem triaxialCrossRatio_ne_one
    (I₁ I₂ I₃ : K) (h32 : I₃ - I₂ ≠ 0) (h31 : I₃ - I₁ ≠ 0) :
    triaxialCrossRatio I₁ I₂ I₃ ≠ 1 := by
  intro h
  unfold triaxialCrossRatio at h
  have hnum : I₂ - I₁ = I₃ - I₁ := (div_eq_one_iff_eq h31).1 h
  apply h32
  linear_combination -hnum

theorem rays_param_eq_two_lambda_sub_one (I₁ I₂ I₃ : K)
    (h_diff : I₃ - I₁ ≠ 0) (h2 : (2 : K) ≠ 0) :
    let lam := triaxialCrossRatio I₁ I₂ I₃
    let κ := raysAsymmetryParam I₁ I₂ I₃
    (κ = 2 * lam - 1) ∧ (lam = 1 / 2 ↔ κ = 0) ∧ (κ = 0 ↔ 2 * I₂ = I₁ + I₃) := by
  dsimp
  have hRel : raysAsymmetryParam I₁ I₂ I₃ = 2 * triaxialCrossRatio I₁ I₂ I₃ - 1 := by
    unfold raysAsymmetryParam triaxialCrossRatio
    field_simp [h_diff]
    ring
  refine ⟨hRel, ?_, ?_⟩
  · rw [hRel]
    constructor
    · intro h
      field_simp [h2] at h ⊢
      linear_combination h
    · intro h
      field_simp [h2] at h ⊢
      linear_combination h
  · unfold raysAsymmetryParam
    rw [div_eq_zero_iff, or_iff_left h_diff, sub_eq_zero]
    constructor <;> intro h <;> linear_combination h

theorem euler_top_2_5_8_is_maximally_triaxial :
    let I₁ : ℝ := 2
    let I₂ : ℝ := 5
    let I₃ : ℝ := 8
    (triaxialCrossRatio I₁ I₂ I₃ = 1 / 2) ∧
    (raysAsymmetryParam I₁ I₂ I₃ = 0) ∧
    (I₃ - I₂ = 3 ∧ I₂ - I₁ = 3) := by
  dsimp
  unfold triaxialCrossRatio raysAsymmetryParam
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The six axis permutations act on λ by the six anharmonic (tripod) Möbius
transformations.  The final entry is `lam / (lam - 1)`, correcting the mislabelled
`1 - lam⁻¹` in the proposal: those agree only at `lam = 1/2`. -/
theorem nuclear_axis_permutations_generate_tripod_s3 (I₁ I₂ I₃ : K)
    (h31 : I₃ - I₁ ≠ 0) (h21 : I₂ - I₁ ≠ 0) (h32 : I₃ - I₂ ≠ 0) :
    let lam := triaxialCrossRatio I₁ I₂ I₃
    (triaxialCrossRatio I₁ I₂ I₃ = lam) ∧
    (triaxialCrossRatio I₃ I₂ I₁ = 1 - lam) ∧
    (triaxialCrossRatio I₁ I₃ I₂ = lam⁻¹) ∧
    (triaxialCrossRatio I₂ I₃ I₁ = (lam - 1) * lam⁻¹) ∧
    (triaxialCrossRatio I₃ I₁ I₂ = (1 - lam)⁻¹) ∧
    (triaxialCrossRatio I₂ I₁ I₃ = lam / (lam - 1)) := by
  dsimp
  have h13 : I₁ - I₃ ≠ 0 := fun h => h31 (by linear_combination -h)
  have h12 : I₁ - I₂ ≠ 0 := fun h => h21 (by linear_combination -h)
  have h23 : I₂ - I₃ ≠ 0 := fun h => h32 (by linear_combination -h)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold triaxialCrossRatio
    field_simp [h13, h31]
    ring
  · unfold triaxialCrossRatio
    field_simp [h23, h31, h21]
  · unfold triaxialCrossRatio
    field_simp [h12, h31, h21]
    ring
  · unfold triaxialCrossRatio
    field_simp [h21, h31, h32]
    ring
  · unfold triaxialCrossRatio
    field_simp [h12, h21, h23]
    ring

-- ============================================================================
-- 4. Tripod group laws (fully general over any field)
-- ============================================================================

/-- The functional reflection `f(lam) = 1 - lam` is an involution. -/
theorem tripod_reflection_involutive (lam : K) :
    1 - (1 - lam) = lam := by
  ring

/-- The Cayley map `c(lam) = (lam - 1) / lam` has order three on the tripod:
`c³ = id`.  This is the order-three generator of the anharmonic group acting
on the axis cross-ratio. -/
theorem tripod_cayley_order_three (lam : K) (h0 : lam ≠ 0) (h1 : lam - 1 ≠ 0) :
    let c : K → K := fun x => (x - 1) / x
    c (c (c lam)) = lam := by
  dsimp
  have hc0 : (lam - 1) / lam ≠ 0 := by
    exact div_ne_zero h1 h0
  have hfirst : (lam - 1) / lam - 1 = -lam⁻¹ := by
    field_simp [h0]
    ring
  have hc1 : (lam - 1) / lam - 1 ≠ 0 := by
    rw [hfirst]
    exact neg_ne_zero.mpr (inv_ne_zero h0)
  field_simp [h0, h1, hc0, hc1]
  ring

/-- The maximally triaxial throat is the fixed point of the functional
reflection, in full generality. -/
theorem tripod_reflection_fixed_point (lam : K) (h2 : (2 : K) ≠ 0) :
    (1 - lam = lam) ↔ lam = 1 / 2 := by
  constructor
  · intro h
    rw [eq_comm]
    apply (div_eq_iff h2).2
    linear_combination h
  · intro h
    have hmul : 1 = lam * 2 := (div_eq_iff h2).1 h.symm
    linear_combination hmul

/-! ## Homogeneous cross-ratio and native axis action (folded from upstream PR #486)

The local `triaxialCrossRatio` is kept as the affine quotient. Upstream defines the
same coordinate as the existing homogeneous four-point cross-ratio with the fourth
column at infinity; `triaxialCrossRatio_eq_homogeneousCrossRatio` proves the two
definitions agree, so the upstream declarations below are stated over the local owner.
-/

noncomputable section UpstreamAxisAction

open InfoGeometry.Projective.ThreePointLogarithmicForms
open InfoGeometry.Projective.Quadrics.PluckerKlein
open InfoGeometry.Geometry.AnharmonicField

/-- The homogeneous cross-ratio with the fourth column at infinity is the affine quotient. -/
theorem homogeneousCrossRatio_at_infinity (a b c : K) :
    homogeneousCrossRatio ![a, b, c, 1] ![1, 1, 1, 0] = (b - a) / (c - a) := by
  unfold homogeneousCrossRatio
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

/-- The local affine owner equals the upstream homogeneous four-point definition. -/
theorem triaxialCrossRatio_eq_homogeneousCrossRatio (a b c : K) :
    triaxialCrossRatio a b c = homogeneousCrossRatio ![a, b, c, 1] ![1, 1, 1, 0] :=
  (homogeneousCrossRatio_at_infinity a b c).symm

theorem triaxialCrossRatio_eq (a b c : K) :
    triaxialCrossRatio a b c = (b - a) / (c - a) := rfl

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

end UpstreamAxisAction

end InfoGeometry.Canonical.TriaxialNuclearTripodBridge
