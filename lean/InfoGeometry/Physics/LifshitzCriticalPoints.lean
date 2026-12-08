/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.LifshitzDispersion

/-!
# Exact critical equations for cubic Lifshitz dispersions

This file treats the actual real polynomial dispersions defined in
`LifshitzDispersion`. It classifies their critical equations and proves the
radius, level and Hessian determinant identities of the noncentral cubic
critical points. For a mirror-preserving unfolding, it distinguishes points
on and off the mirror and proves strict negativity of the off-mirror Hessian
determinant.

Provenance: arXiv:2612.09012v1, Sections III.3 and VI.5. These are exact
polynomial statements. They do not assert persistence under higher-order
remainders, Milnor numbers, or changes in topology of global sublevel sets.
-/

namespace InfoGeometry.Physics.Lifshitz

/-- The critical equations split into the mirror axis and the other branch.
The nonzero cubic coefficient is used to cancel it in the reverse implication. -/
theorem cubic_critical_iff (α b x y : ℝ) (hb : b ≠ 0) :
    (cubicDx α b x y = 0 ∧ cubicDy α b x y = 0) ↔
      (y = 0 ∧ x * (2 * α + 3 * b * x) = 0) ∨
      (3 * b * x = α ∧ 3 * b ^ 2 * y ^ 2 = α ^ 2) := by
  constructor
  · rintro ⟨hdx, hdy⟩
    by_cases hy : y = 0
    · left
      refine ⟨hy, ?_⟩
      simp only [cubicDx, hy] at hdx
      nlinarith only [hdx]
    · right
      have hlin : α - 3 * b * x = 0 := by
        exact (mul_eq_zero.mp hdy).resolve_left
          (mul_ne_zero (by norm_num) hy)
      have hx : 3 * b * x = α := by linarith only [hlin]
      refine ⟨hx, ?_⟩
      have hidentity :
          3 * b ^ 2 * y ^ 2 - α ^ 2 =
            (3 * b * x - α) * (b * x + α) - b * cubicDx α b x y := by
        unfold cubicDx
        ring
      rw [hx, hdx] at hidentity
      nlinarith only [hidentity]
  · rintro (⟨hy, hx⟩ | ⟨hx, hy⟩)
    · constructor
      · simp only [cubicDx, hy]
        nlinarith only [hx]
      · simp [cubicDy, hy]
    · have hbdx : b * cubicDx α b x y = 0 := by
        calc
          b * cubicDx α b x y =
              (3 * b * x - α) * (b * x + α) -
                (3 * b ^ 2 * y ^ 2 - α ^ 2) := by
            unfold cubicDx
            ring
          _ = 0 := by rw [hx, hy]; ring
      refine ⟨(mul_eq_zero.mp hbdx).resolve_left hb, ?_⟩
      unfold cubicDy
      rw [hx]
      ring

/-- A denominator-free radius identity for any noncentral critical point. -/
theorem cubic_noncentral_radius_mul (α b x y : ℝ) (hb : b ≠ 0)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0)
    (hnoncentral : x ≠ 0 ∨ y ≠ 0) :
    9 * b ^ 2 * (x ^ 2 + y ^ 2) = 4 * α ^ 2 := by
  rcases (cubic_critical_iff α b x y hb).mp hcrit with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · have hx0 : x ≠ 0 := by
      rcases hnoncentral with hx0 | hy0
      · exact hx0
      · exact False.elim (hy0 hy)
    have hlin : 2 * α + 3 * b * x = 0 :=
      (mul_eq_zero.mp hx).resolve_left hx0
    have heq : 3 * b * x = -(2 * α) := by linarith only [hlin]
    have hsq := congrArg (fun u : ℝ => u ^ 2) heq
    rw [hy]
    nlinarith only [hsq]
  · have hsq := congrArg (fun u : ℝ => u ^ 2) hx
    nlinarith only [hsq, hy]

/-- The exact squared radius; the denominator is nonzero by `hb`. -/
theorem cubic_noncentral_radius (α b x y : ℝ) (hb : b ≠ 0)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0)
    (hnoncentral : x ≠ 0 ∨ y ≠ 0) :
    x ^ 2 + y ^ 2 = 4 * α ^ 2 / (9 * b ^ 2) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))).mpr
  nlinarith only [cubic_noncentral_radius_mul α b x y hb hcrit hnoncentral]

/-- Euler's polynomial identity fixes the critical energy in terms of its radius. -/
theorem cubic_critical_energy_radius (α b x y : ℝ)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0) :
    3 * cubicDispersion α b x y = α * (x ^ 2 + y ^ 2) := by
  calc
    3 * cubicDispersion α b x y =
        α * (x ^ 2 + y ^ 2) + x * cubicDx α b x y + y * cubicDy α b x y := by
      unfold cubicDispersion cubicDx cubicDy
      ring
    _ = α * (x ^ 2 + y ^ 2) := by rw [hcrit.1, hcrit.2]; ring

/-- A denominator-free common energy for the three noncentral critical points. -/
theorem cubic_noncentral_energy_mul (α b x y : ℝ) (hb : b ≠ 0)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0)
    (hnoncentral : x ≠ 0 ∨ y ≠ 0) :
    27 * b ^ 2 * cubicDispersion α b x y = 4 * α ^ 3 := by
  calc
    27 * b ^ 2 * cubicDispersion α b x y =
        9 * b ^ 2 * (3 * cubicDispersion α b x y) := by ring
    _ = 9 * b ^ 2 * (α * (x ^ 2 + y ^ 2)) := by
      rw [cubic_critical_energy_radius α b x y hcrit]
    _ = α * (9 * b ^ 2 * (x ^ 2 + y ^ 2)) := by ring
    _ = α * (4 * α ^ 2) := by
      rw [cubic_noncentral_radius_mul α b x y hb hcrit hnoncentral]
    _ = 4 * α ^ 3 := by ring

/-- The exact common critical energy, with a certified nonzero denominator. -/
theorem cubic_noncentral_energy (α b x y : ℝ) (hb : b ≠ 0)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0)
    (hnoncentral : x ≠ 0 ∨ y ≠ 0) :
    cubicDispersion α b x y = 4 * α ^ 3 / (27 * b ^ 2) := by
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))).mpr
  nlinarith only [cubic_noncentral_energy_mul α b x y hb hcrit hnoncentral]

/-- Every noncentral critical point has the same Hessian determinant. -/
theorem cubic_noncentral_hessianDet (α b x y : ℝ) (hb : b ≠ 0)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0)
    (hnoncentral : x ≠ 0 ∨ y ≠ 0) :
    cubicHessianDet α b x y = -(12 * α ^ 2) := by
  calc
    cubicHessianDet α b x y =
        4 * α ^ 2 - 4 * (9 * b ^ 2 * (x ^ 2 + y ^ 2)) := by
      unfold cubicHessianDet
      ring
    _ = -(12 * α ^ 2) := by
      rw [cubic_noncentral_radius_mul α b x y hb hcrit hnoncentral]
      ring

/-- Strict negativity gives the nondegenerate saddle signature when the tuning is nonzero. -/
theorem cubic_noncentral_hessianDet_neg (α b x y : ℝ) (hb : b ≠ 0) (hα : α ≠ 0)
    (hcrit : cubicDx α b x y = 0 ∧ cubicDy α b x y = 0)
    (hnoncentral : x ≠ 0 ∨ y ≠ 0) :
    cubicHessianDet α b x y < 0 := by
  rw [cubic_noncentral_hessianDet α b x y hb hcrit hnoncentral]
  have hpos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  nlinarith only [hpos]

/-- The origin is a critical point for all cubic parameters. -/
theorem cubic_origin_critical (α b : ℝ) :
    cubicDx α b 0 0 = 0 ∧ cubicDy α b 0 0 = 0 := by
  simp [cubicDx, cubicDy]

/-- The axis branch supplies an explicit critical point, including the tuned origin. -/
theorem cubic_axis_critical (α b : ℝ) (hb : b ≠ 0) :
    cubicDx α b (-(2 * α) / (3 * b)) 0 = 0 ∧
      cubicDy α b (-(2 * α) / (3 * b)) 0 = 0 := by
  apply (cubic_critical_iff α b (-(2 * α) / (3 * b)) 0 hb).mpr
  left
  refine ⟨rfl, ?_⟩
  field_simp [hb]
  ring

/-- A real square root parameter constructs either off-axis critical point.
Taking `s = Real.sqrt 3` or its negative gives the two familiar coordinates. -/
theorem cubic_offaxis_critical (α b s : ℝ) (hb : b ≠ 0) (hs : s ^ 2 = 3) :
    cubicDx α b (α / (3 * b)) (s * α / (3 * b)) = 0 ∧
      cubicDy α b (α / (3 * b)) (s * α / (3 * b)) = 0 := by
  apply (cubic_critical_iff α b (α / (3 * b)) (s * α / (3 * b)) hb).mpr
  right
  constructor
  · field_simp [hb]
  · rw [div_pow, mul_pow, hs]
    field_simp [hb]

/-- The off-axis witness really lies off the mirror when the tuning is nonzero. -/
theorem cubic_offaxis_y_ne_zero (α b s : ℝ) (hb : b ≠ 0) (hα : α ≠ 0)
    (hs : s ^ 2 = 3) : s * α / (3 * b) ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  exact div_ne_zero (mul_ne_zero hs0 hα) (mul_ne_zero (by norm_num) hb)

/-- A mirror critical point is on the mirror or on its explicitly determined other branch. -/
theorem mirror_critical_iff (c t x y : ℝ) :
    (mirrorDx c t x y = 0 ∧ mirrorDy c t x y = 0) ↔
      (y = 0 ∧ 3 * x ^ 2 + t = 0) ∨
      (3 * x = c ∧ 3 * y ^ 2 = 3 * x ^ 2 + t) := by
  constructor
  · rintro ⟨hdx, hdy⟩
    by_cases hy : y = 0
    · left
      refine ⟨hy, ?_⟩
      simpa [mirrorDx, hy] using hdx
    · right
      have hlin : c - 3 * x = 0 := by
        exact (mul_eq_zero.mp hdy).resolve_left (mul_ne_zero (by norm_num) hy)
      constructor
      · linarith only [hlin]
      · unfold mirrorDx at hdx
        linarith only [hdx]
  · rintro (⟨hy, hx⟩ | ⟨hx, hy⟩)
    · constructor
      · simpa [mirrorDx, hy] using hx
      · simp [mirrorDy, hy]
    · constructor
      · unfold mirrorDx
        linarith only [hy]
      · unfold mirrorDy
        rw [hx]
        ring

/-- On-mirror critical points require nonpositive unfolding parameter. -/
theorem mirror_axis_parameter_nonpos (c t x : ℝ)
    (hcrit : mirrorDx c t x 0 = 0 ∧ mirrorDy c t x 0 = 0) : t ≤ 0 := by
  have hdx := hcrit.1
  norm_num [mirrorDx] at hdx
  nlinarith only [hdx, sq_nonneg x]

/-- The two off-mirror points satisfy the exact squared-height equation. -/
theorem mirror_offaxis_height (c t x y : ℝ)
    (hcrit : mirrorDx c t x y = 0 ∧ mirrorDy c t x y = 0) (hy0 : y ≠ 0) :
    9 * y ^ 2 = c ^ 2 + 3 * t := by
  rcases (mirror_critical_iff c t x y).mp hcrit with ⟨hy, _⟩ | ⟨hx, hy⟩
  · exact False.elim (hy0 hy)
  · have hsq := congrArg (fun u : ℝ => u ^ 2) hx
    nlinarith only [hsq, hy]

/-- Off-mirror critical points require the strict side of the fold curve. -/
theorem mirror_offaxis_parameter_pos (c t x y : ℝ)
    (hcrit : mirrorDx c t x y = 0 ∧ mirrorDy c t x y = 0) (hy0 : y ≠ 0) :
    0 < c ^ 2 + 3 * t := by
  rw [← mirror_offaxis_height c t x y hcrit hy0]
  have hpos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  nlinarith only [hpos]

/-- The exact off-mirror Hessian determinant. -/
theorem mirror_offaxis_hessianDet (c t x y : ℝ)
    (hcrit : mirrorDx c t x y = 0 ∧ mirrorDy c t x y = 0) (hy0 : y ≠ 0) :
    mirrorHessianDet c t x y = -(36 * y ^ 2) := by
  rcases (mirror_critical_iff c t x y).mp hcrit with ⟨hy, _⟩ | ⟨hx, _⟩
  · exact False.elim (hy0 hy)
  · unfold mirrorHessianDet
    rw [hx]
    ring

/-- Every off-mirror critical point has a nondegenerate saddle Hessian. -/
theorem mirror_offaxis_hessianDet_neg (c t x y : ℝ)
    (hcrit : mirrorDx c t x y = 0 ∧ mirrorDy c t x y = 0) (hy0 : y ≠ 0) :
    mirrorHessianDet c t x y < 0 := by
  rw [mirror_offaxis_hessianDet c t x y hcrit hy0]
  have hpos : 0 < y ^ 2 := sq_pos_of_ne_zero hy0
  nlinarith only [hpos]

/-- The cubic branch classification stated directly with native partial derivatives. -/
theorem cubic_derivatives_zero_iff (α b x y : ℝ) (hb : b ≠ 0) :
    (deriv (fun u => cubicDispersion α b u y) x = 0 ∧
      deriv (fun v => cubicDispersion α b x v) y = 0) ↔
      (y = 0 ∧ x * (2 * α + 3 * b * x) = 0) ∨
      (3 * b * x = α ∧ 3 * b ^ 2 * y ^ 2 = α ^ 2) := by
  simpa only [deriv_cubic_left, deriv_cubic_right] using cubic_critical_iff α b x y hb

/-- The mirror branch classification stated directly with native partial derivatives. -/
theorem mirror_derivatives_zero_iff (c t x y : ℝ) :
    (deriv (fun u => mirrorDispersion c t u y) x = 0 ∧
      deriv (fun v => mirrorDispersion c t x v) y = 0) ↔
      (y = 0 ∧ 3 * x ^ 2 + t = 0) ∨
      (3 * x = c ∧ 3 * y ^ 2 = 3 * x ^ 2 + t) := by
  simpa only [deriv_mirror_left, deriv_mirror_right] using mirror_critical_iff c t x y

end InfoGeometry.Physics.Lifshitz
