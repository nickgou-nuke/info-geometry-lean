/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Noncommutative row-column bounds for bimodule convex combinations

The carrier is an arbitrary C*-algebra with its native C*-norm, multiplication,
star, and positive order. The proof uses Mathlib's finite Hilbert C*-module
`C⋆ᵐᵒᵈ(A, ι → A)` and its Cauchy-Schwarz theorem; no commutativity of the
operator coefficients is imposed.

For `‖x i‖ ≤ 1`, the coefficient conditions `∑ a i * star (a i) ≤ 1` and
`∑ star (b i) * b i ≤ 1` imply `‖∑ a i * x i * b i‖ ≤ 1`. A radius version is
included. In particular, normalized coefficients give the regular-bimodule
case of Kian--Dehghani, *A noncommutative convexity in C*-bimodules*, Theorem 10.

This file does not construct an abstract Hilbert A-B-bimodule, its linking
algebra, or matrix amplification of an arbitrary such module.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.CStarBimoduleConvexity

open scoped BigOperators WithCStarModule InnerProductSpace

section Nonunital

variable {A ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype ι]

/-- Noncommutative finite Cauchy-Schwarz, with the two coefficient orientations
kept explicit. The Hilbert-module norm is not the pointwise supremum norm. -/
theorem norm_sum_mul_le_sqrt_row_mul_sqrt_column (a b : ι → A) :
    ‖∑ i, a i * b i‖ ≤
      Real.sqrt ‖∑ i, a i * star (a i)‖ *
        Real.sqrt ‖∑ i, star (b i) * b i‖ := by
  let u : C⋆ᵐᵒᵈ(A, ι → A) :=
    (WithCStarModule.equiv A (ι → A)).symm (fun i => star (b i))
  let v : C⋆ᵐᵒᵈ(A, ι → A) := (WithCStarModule.equiv A (ι → A)).symm a
  have hinner : inner A u v = ∑ i, a i * b i := by
    simp only [WithCStarModule.pi_inner, WithCStarModule.inner_def, u, v,
      WithCStarModule.equiv_symm_pi_apply, star_star]
  have hu : ‖u‖ = Real.sqrt ‖∑ i, star (b i) * b i‖ := by
    simp only [WithCStarModule.pi_norm, WithCStarModule.inner_def, u,
      WithCStarModule.equiv_symm_pi_apply, star_star]
  have hv : ‖v‖ = Real.sqrt ‖∑ i, a i * star (a i)‖ := by
    simp only [WithCStarModule.pi_norm, WithCStarModule.inner_def, v,
      WithCStarModule.equiv_symm_pi_apply]
  calc
    ‖∑ i, a i * b i‖ = ‖inner A u v‖ := congrArg norm hinner.symm
    _ ≤ ‖u‖ * ‖v‖ :=
      CStarModule.norm_inner_le (A := A) C⋆ᵐᵒᵈ(A, ι → A) (x := u) (y := v)
    _ = _ := by rw [hu, hv, mul_comm]

end Nonunital

section Unital

variable {A ι : Type*} [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype ι]

private theorem star_mul_self_le_one_of_norm_le_one (x : A) (hx : ‖x‖ ≤ 1) :
    star x * x ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg
    (star x * x) (star_mul_self_nonneg x)).mp
  rw [CStarRing.norm_star_mul_self]
  simpa only [one_mul] using mul_le_mul hx hx (norm_nonneg x) zero_le_one

/-- A finite family of contractions may be inserted between an operator row
and an operator column without increasing their product bound. -/
theorem norm_sum_mul_mul_le_sqrt_row_mul_sqrt_column
    (a x b : ι → A) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖∑ i, a i * x i * b i‖ ≤
      Real.sqrt ‖∑ i, a i * star (a i)‖ *
        Real.sqrt ‖∑ i, star (b i) * b i‖ := by
  have hsum :
      (∑ i, star (x i * b i) * (x i * b i)) ≤ ∑ i, star (b i) * b i := by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [star_mul, mul_assoc, mul_one] using
      star_left_conjugate_le_conjugate
        (star_mul_self_le_one_of_norm_le_one (x i) (hx i)) (b i)
  have hnonneg : (0 : A) ≤ ∑ i, star (x i * b i) * (x i * b i) :=
    Finset.sum_nonneg fun i _ => star_mul_self_nonneg (x i * b i)
  have hnorm := CStarAlgebra.norm_le_norm_of_le_of_nonneg hsum hnonneg
  calc
    ‖∑ i, a i * x i * b i‖ ≤
        Real.sqrt ‖∑ i, a i * star (a i)‖ *
          Real.sqrt ‖∑ i, star (x i * b i) * (x i * b i)‖ := by
      simpa only [mul_assoc] using
        norm_sum_mul_le_sqrt_row_mul_sqrt_column a (fun i => x i * b i)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (Real.sqrt_nonneg _)

/-- The closed unit ball is stable under two-sided combinations with
independently contractive row and column coefficients. -/
theorem norm_sum_mul_mul_le_one_of_sums_le
    (a x b : ι → A)
    (ha : (∑ i, a i * star (a i)) ≤ 1)
    (hb : (∑ i, star (b i) * b i) ≤ 1)
    (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖∑ i, a i * x i * b i‖ ≤ 1 := by
  have ha0 : (0 : A) ≤ ∑ i, a i * star (a i) :=
    Finset.sum_nonneg fun i _ => mul_star_self_nonneg (a i)
  have hb0 : (0 : A) ≤ ∑ i, star (b i) * b i :=
    Finset.sum_nonneg fun i _ => star_mul_self_nonneg (b i)
  have hA : Real.sqrt ‖∑ i, a i * star (a i)‖ ≤ 1 :=
    Real.sqrt_le_one.mpr <|
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ ha0).mpr ha
  have hB : Real.sqrt ‖∑ i, star (b i) * b i‖ ≤ 1 :=
    Real.sqrt_le_one.mpr <|
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ hb0).mpr hb
  calc
    ‖∑ i, a i * x i * b i‖ ≤
        Real.sqrt ‖∑ i, a i * star (a i)‖ *
          Real.sqrt ‖∑ i, star (b i) * b i‖ :=
      norm_sum_mul_mul_le_sqrt_row_mul_sqrt_column a x b hx
    _ ≤ 1 * 1 := mul_le_mul hA hB (Real.sqrt_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Every closed ball centered at zero has the same two-sided stability.
The radius is a fixed nonnegative real number throughout the combination. -/
theorem norm_sum_mul_mul_le_of_sums_le
    (a x b : ι → A) {r : ℝ} (hr : 0 ≤ r)
    (ha : (∑ i, a i * star (a i)) ≤ 1)
    (hb : (∑ i, star (b i) * b i) ≤ 1)
    (hx : ∀ i, ‖x i‖ ≤ r) :
    ‖∑ i, a i * x i * b i‖ ≤ r := by
  by_cases hr0 : r = 0
  · subst r
    have hzero : ∀ i, x i = 0 := fun i =>
      norm_eq_zero.mp (le_antisymm (hx i) (norm_nonneg _))
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, norm_zero, le_refl]
  · let y : ι → A := fun i => r⁻¹ • x i
    have hy : ∀ i, ‖y i‖ ≤ 1 := by
      intro i
      calc
        ‖y i‖ = r⁻¹ * ‖x i‖ := by
          simp only [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr)]
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left (hx i) (inv_nonneg.mpr hr)
        _ = 1 := inv_mul_cancel₀ hr0
    have hscale :
        (∑ i, a i * x i * b i) = r • ∑ i, a i * y i * b i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, mul_smul_comm, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ hr0, one_smul]
    calc
      ‖∑ i, a i * x i * b i‖ = r * ‖∑ i, a i * y i * b i‖ := by
        rw [hscale, norm_smul, Real.norm_of_nonneg hr]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left
        (norm_sum_mul_mul_le_one_of_sums_le a y b ha hb hy) hr
      _ = r := mul_one r

/-- The paper's regular-bimodule ball theorem, with both normalization
equalities and a fixed radius displayed in the statement. -/
theorem norm_sum_mul_mul_le_of_sums_eq
    (a x b : ι → A) {r : ℝ} (hr : 0 ≤ r)
    (ha : (∑ i, a i * star (a i)) = 1)
    (hb : (∑ i, star (b i) * b i) = 1)
    (hx : ∀ i, ‖x i‖ ≤ r) :
    ‖∑ i, a i * x i * b i‖ ≤ r :=
  norm_sum_mul_mul_le_of_sums_le a x b hr ha.le hb.le hx

end Unital

end InfoGeometry.OperatorAlgebra.CStarBimoduleConvexity
