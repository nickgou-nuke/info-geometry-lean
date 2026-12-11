/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.LifshitzCriticalPoints
import Mathlib.Analysis.Real.Sqrt
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Four-point parametrization of the detuned cubic critical locus

The parametrization is complete when the cubic coefficient is nonzero and
injective when the tuning parameter is also nonzero. Its proof uses the
critical branch equations and factorization of a difference of squares over
the reals. No topology or Milnor-number assertion is made.

Provenance: arXiv:2612.09012v1, Section III.3.
-/

namespace InfoGeometry.Physics.Lifshitz

/-- The center, the axis critical point, and the two off-axis critical points. -/
noncomputable def cubicCriticalPoint (α b : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (-(2 * α) / (3 * b), 0),
    (α / (3 * b), Real.sqrt 3 * α / (3 * b)),
    (α / (3 * b), -(Real.sqrt 3 * α / (3 * b)))]

/-- Every listed point satisfies both actual polynomial critical equations. -/
theorem cubicCriticalPoint_critical (α b : ℝ) (hb : b ≠ 0) (i : Fin 4) :
    cubicDx α b (cubicCriticalPoint α b i).1 (cubicCriticalPoint α b i).2 = 0 ∧
      cubicDy α b (cubicCriticalPoint α b i).1 (cubicCriticalPoint α b i).2 = 0 := by
  have hs : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simpa [cubicCriticalPoint] using cubic_origin_critical α b
  · simpa [cubicCriticalPoint] using cubic_axis_critical α b hb
  · simpa [cubicCriticalPoint] using cubic_offaxis_critical α b (Real.sqrt 3) hb hs
  · have hsneg : (-Real.sqrt 3) ^ 2 = (3 : ℝ) := by simp
    simpa [cubicCriticalPoint, neg_mul, neg_div] using
      cubic_offaxis_critical α b (-Real.sqrt 3) hb hsneg

/-- The displayed four points exhaust the critical locus.
At zero tuning the four labels coincide; injectivity is established separately. -/
theorem cubic_critical_iff_exists_index (α b x y : ℝ) (hb : b ≠ 0) :
    (cubicDx α b x y = 0 ∧ cubicDy α b x y = 0) ↔
      ∃ i : Fin 4, cubicCriticalPoint α b i = (x, y) := by
  have hden : 3 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hs : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · intro hcrit
    rcases (cubic_critical_iff α b x y hb).mp hcrit with ⟨hy, hx⟩ | ⟨hx, hy⟩
    · rcases mul_eq_zero.mp hx with hx0 | hlin
      · refine ⟨0, ?_⟩
        simp [cubicCriticalPoint, hx0, hy]
      · have hxcoord : x = -(2 * α) / (3 * b) := by
          apply (eq_div_iff hden).mpr
          nlinarith only [hlin]
        refine ⟨1, ?_⟩
        simp [cubicCriticalPoint, hxcoord, hy]
    · have hxcoord : x = α / (3 * b) := by
        apply (eq_div_iff hden).mpr
        nlinarith only [hx]
      have hfactor :
          (3 * b * y - Real.sqrt 3 * α) *
            (3 * b * y + Real.sqrt 3 * α) = 0 := by
        calc
          (3 * b * y - Real.sqrt 3 * α) *
              (3 * b * y + Real.sqrt 3 * α) =
              3 * (3 * b ^ 2 * y ^ 2) - (Real.sqrt 3) ^ 2 * α ^ 2 := by ring
          _ = 0 := by rw [hy, hs]; ring
      rcases mul_eq_zero.mp hfactor with hminus | hplus
      · have hycoord : y = Real.sqrt 3 * α / (3 * b) := by
          apply (eq_div_iff hden).mpr
          nlinarith only [hminus]
        refine ⟨2, ?_⟩
        simp [cubicCriticalPoint, hxcoord, hycoord]
      · have hycoord : y = -(Real.sqrt 3 * α / (3 * b)) := by
          rw [← neg_div]
          apply (eq_div_iff hden).mpr
          nlinarith only [hplus]
        refine ⟨3, ?_⟩
        simp [cubicCriticalPoint, hxcoord, hycoord]
  · rintro ⟨i, hi⟩
    have hcrit := cubicCriticalPoint_critical α b hb i
    simpa only [hi] using hcrit

/-- Nonzero tuning makes the four critical points pairwise distinct. -/
theorem cubicCriticalPoint_injective (α b : ℝ) (hα : α ≠ 0) (hb : b ≠ 0) :
    Function.Injective (cubicCriticalPoint α b) := by
  have hden : 3 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hs : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have haxis : -(2 * α) / (3 * b) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hα)) hden
  have hy : Real.sqrt 3 * α / (3 * b) ≠ 0 :=
    cubic_offaxis_y_ne_zero α b (Real.sqrt 3) hb hα hs
  have hyneg : Real.sqrt 3 * α / (3 * b) ≠ -(Real.sqrt 3 * α / (3 * b)) := by
    intro heq
    have hz : Real.sqrt 3 * α / (3 * b) = 0 := by linarith only [heq]
    exact hy hz
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [cubicCriticalPoint, Prod.mk.injEq, Ne.symm haxis, Ne.symm hy, Ne.symm hyneg]

/-- Exactly four points have vanishing native partial derivatives when both
the cubic coefficient and the detuning are nonzero. -/
theorem cubic_critical_locus_card (α b : ℝ) (hα : α ≠ 0) (hb : b ≠ 0) :
    Nat.card {p : ℝ × ℝ //
      deriv (fun u => cubicDispersion α b u p.2) p.1 = 0 ∧
      deriv (fun v => cubicDispersion α b p.1 v) p.2 = 0} = 4 := by
  let point : Fin 4 → {p : ℝ × ℝ //
      deriv (fun u => cubicDispersion α b u p.2) p.1 = 0 ∧
      deriv (fun v => cubicDispersion α b p.1 v) p.2 = 0} :=
    fun i => ⟨cubicCriticalPoint α b i, by
      simpa only [deriv_cubic_left, deriv_cubic_right] using
        cubicCriticalPoint_critical α b hb i⟩
  have hinj : Function.Injective point := by
    intro i j hij
    apply cubicCriticalPoint_injective α b hα hb
    exact congrArg Subtype.val hij
  have hsurj : Function.Surjective point := by
    intro p
    have hcrit : cubicDx α b p.val.1 p.val.2 = 0 ∧
        cubicDy α b p.val.1 p.val.2 = 0 := by
      simpa only [deriv_cubic_left, deriv_cubic_right] using p.property
    obtain ⟨i, hi⟩ := (cubic_critical_iff_exists_index α b p.val.1 p.val.2 hb).mp hcrit
    exact ⟨i, Subtype.ext hi⟩
  calc
    Nat.card {p : ℝ × ℝ //
      deriv (fun u => cubicDispersion α b u p.2) p.1 = 0 ∧
      deriv (fun v => cubicDispersion α b p.1 v) p.2 = 0} = Nat.card (Fin 4) :=
        Nat.card_congr (Equiv.ofBijective point ⟨hinj, hsurj⟩).symm
    _ = 4 := by simp

end InfoGeometry.Physics.Lifshitz
