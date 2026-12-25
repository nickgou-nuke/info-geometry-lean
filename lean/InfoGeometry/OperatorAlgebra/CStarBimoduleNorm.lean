/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Abel
import InfoGeometry.OperatorAlgebra.BimoduleConvexity

/-!
# A positive defect proof of bimodule norm-ball stability

Source-only candidate: no compiler acceptance is claimed for this file.

Theorem 10 of Kian--Dehghani, *A noncommutative convexity in C*-bimodules*,
Surveys Math. Appl. 12 (2017), 7--21, asserts norm-ball stability under a
normalized row action and a normalized column action. The matrix-inner-product
indices in the paper require correction. This development instead expands a
sum of positive right-module inner products.

The carrier is Mathlib's native CStarModule over the opposite of B, with
an actual unital A-module action and an explicit adjointability law.
The norm estimate is a conclusion, not an assumed structure field.
No trace, matrix dimension, scalar commutativity, or fullness is used.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder InnerProductSpace

namespace InfoGeometry.OperatorAlgebra

section NativeRightModule

variable {A B E ι : Type*}
  [Ring A] [StarRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [Module A E]
  [Fintype ι]

/-- The exact positive defect of a normalized row action on a right C*-module. -/
theorem cstarModule_row_defect_identity
    (hAdj : ∀ (a : A) (x y : E),
      ⟪a • x, y⟫_Bᵐᵒᵖ = ⟪x, star a • y⟫_Bᵐᵒᵖ)
    (a : ι → A) (y : ι → E)
    (ha : ∑ i, a i * star (a i) = 1) :
    let z := ∑ i, a i • y i
    (∑ i, ⟪y i - star (a i) • z, y i - star (a i) • z⟫_Bᵐᵒᵖ) =
      (∑ i, ⟪y i, y i⟫_Bᵐᵒᵖ) - ⟪z, z⟫_Bᵐᵒᵖ := by
  classical
  let z := ∑ i, a i • y i
  change (∑ i, ⟪y i - star (a i) • z, y i - star (a i) • z⟫_Bᵐᵒᵖ) =
    (∑ i, ⟪y i, y i⟫_Bᵐᵒᵖ) - ⟪z, z⟫_Bᵐᵒᵖ
  have hcross₁ :
      (∑ i, ⟪y i, star (a i) • z⟫_Bᵐᵒᵖ) = ⟪z, z⟫_Bᵐᵒᵖ := by
    calc
      _ = ∑ i, ⟪a i • y i, z⟫_Bᵐᵒᵖ := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hAdj (a i) (y i) z).symm
      _ = ⟪z, z⟫_Bᵐᵒᵖ := by
        simpa only [z] using
          (CStarModule.inner_sum_left (A := Bᵐᵒᵖ)
            (s := Finset.univ) (x := fun i => a i • y i) (y := z)).symm
  have hcross₂ :
      (∑ i, ⟪star (a i) • z, y i⟫_Bᵐᵒᵖ) = ⟪z, z⟫_Bᵐᵒᵖ := by
    calc
      _ = ∑ i, ⟪z, a i • y i⟫_Bᵐᵒᵖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hAdj, star_star]
      _ = ⟪z, z⟫_Bᵐᵒᵖ := by
        simpa only [z] using
          (CStarModule.inner_sum_right (A := Bᵐᵒᵖ)
            (s := Finset.univ) (x := z) (y := fun i => a i • y i)).symm
  have hdiag :
      (∑ i, ⟪star (a i) • z, star (a i) • z⟫_Bᵐᵒᵖ) =
        ⟪z, z⟫_Bᵐᵒᵖ := by
    calc
      _ = ∑ i, ⟪z, a i • (star (a i) • z)⟫_Bᵐᵒᵖ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hAdj, star_star]
      _ = ⟪z, (∑ i, a i * star (a i)) • z⟫_Bᵐᵒᵖ := by
        simp only [Finset.sum_smul, mul_smul, CStarModule.inner_sum_right]
      _ = ⟪z, z⟫_Bᵐᵒᵖ := by rw [ha, one_smul]
  simp only [CStarModule.inner_sub_left, CStarModule.inner_sub_right,
    Finset.sum_sub_distrib]
  rw [hcross₁, hcross₂, hdiag]
  abel

/-- The order inequality obtained by positivity of the row defect. -/
theorem cstarModule_row_inner_le
    (hAdj : ∀ (a : A) (x y : E),
      ⟪a • x, y⟫_Bᵐᵒᵖ = ⟪x, star a • y⟫_Bᵐᵒᵖ)
    (a : ι → A) (y : ι → E)
    (ha : ∑ i, a i * star (a i) = 1) :
    ⟪∑ i, a i • y i, ∑ i, a i • y i⟫_Bᵐᵒᵖ ≤
      ∑ i, ⟪y i, y i⟫_Bᵐᵒᵖ := by
  classical
  let z := ∑ i, a i • y i
  have hnonneg :
      0 ≤ ∑ i, ⟪y i - star (a i) • z, y i - star (a i) • z⟫_Bᵐᵒᵖ :=
    Finset.sum_nonneg fun _ _ => CStarModule.inner_self_nonneg
  have hdefect := cstarModule_row_defect_identity hAdj a y ha
  change (∑ i, ⟪y i - star (a i) • z, y i - star (a i) • z⟫_Bᵐᵒᵖ) =
    (∑ i, ⟪y i, y i⟫_Bᵐᵒᵖ) - ⟪z, z⟫_Bᵐᵒᵖ at hdefect
  rw [hdefect] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- A natural module norm bound gives the corresponding C*-valued order bound. -/
theorem cstarModule_inner_self_le_of_norm_le
    (x : E) {M : ℝ} (hx : ‖x‖ ≤ M) :
    ⟪x, x⟫_Bᵐᵒᵖ ≤ M ^ 2 • (1 : Bᵐᵒᵖ) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap
    ⟪x, x⟫_Bᵐᵒᵖ (sq_nonneg M) CStarModule.inner_self_nonneg).mp
  rw [← CStarModule.norm_sq_eq (Bᵐᵒᵖ)]
  exact pow_le_pow_left₀ (norm_nonneg x) hx 2

/-- The full two-family norm bound in a native right C*-module.

The left row is normalized by a_i a_i*, while the right column is normalized
by b_i* b_i. The two coefficient families are independent.
-/
theorem cstarModule_bimodule_norm_le
    (hAdj : ∀ (a : A) (x y : E),
      ⟪a • x, y⟫_Bᵐᵒᵖ = ⟪x, star a • y⟫_Bᵐᵒᵖ)
    (a : ι → A) (b : ι → B) (x : ι → E)
    (ha : ∑ i, a i * star (a i) = 1)
    (hb : ∑ i, star (b i) * b i = 1)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) :
    ‖∑ i, a i • (MulOpposite.op (b i) • x i)‖ ≤ M := by
  classical
  let z := ∑ i, a i • (MulOpposite.op (b i) • x i)
  have hbop :
      (∑ i, MulOpposite.op (b i) * star (MulOpposite.op (b i))) = 1 := by
    simpa only [Finset.op_sum, MulOpposite.op_mul, MulOpposite.op_star,
      MulOpposite.op_one] using congrArg (MulOpposite.op : B → Bᵐᵒᵖ) hb
  have hbound : ⟪z, z⟫_Bᵐᵒᵖ ≤ M ^ 2 • (1 : Bᵐᵒᵖ) := by
    calc
      _ ≤ ∑ i, ⟪MulOpposite.op (b i) • x i,
          MulOpposite.op (b i) • x i⟫_Bᵐᵒᵖ :=
        cstarModule_row_inner_le hAdj a
          (fun i => MulOpposite.op (b i) • x i) ha
      _ = ∑ i, MulOpposite.op (b i) * ⟪x i, x i⟫_Bᵐᵒᵖ *
          star (MulOpposite.op (b i)) := by
        simp only [CStarModule.inner_op_smul_left, CStarModule.inner_op_smul_right, mul_assoc]
      _ ≤ ∑ i, MulOpposite.op (b i) * (M ^ 2 • (1 : Bᵐᵒᵖ)) *
          star (MulOpposite.op (b i)) := by
        apply Finset.sum_le_sum
        intro i _
        exact star_right_conjugate_le_conjugate
          (cstarModule_inner_self_le_of_norm_le (B := B) (x i) (hx i))
          (MulOpposite.op (b i))
      _ = M ^ 2 • (∑ i, MulOpposite.op (b i) *
          star (MulOpposite.op (b i))) := by
        simp only [mul_smul_comm, smul_mul_assoc, mul_one, ← Finset.smul_sum]
      _ = M ^ 2 • (1 : Bᵐᵒᵖ) := by rw [hbop]
  have hnormsq : ‖z‖ ^ 2 ≤ M ^ 2 := by
    rw [CStarModule.norm_sq_eq (Bᵐᵒᵖ)]
    apply (CStarAlgebra.norm_le_iff_le_algebraMap
      ⟪z, z⟫_Bᵐᵒᵖ (sq_nonneg M) CStarModule.inner_self_nonneg).mpr
    simpa only [Algebra.algebraMap_eq_smul_one] using hbound
  exact (sq_le_sq₀ (norm_nonneg z) hM).mp hnormsq

/-- The same estimate in the opposite written action order on a genuine bimodule. -/
theorem cstarModule_bimodule_norm_le_rightAction
    [SMulCommClass A Bᵐᵒᵖ E]
    (hAdj : ∀ (a : A) (x y : E),
      ⟪a • x, y⟫_Bᵐᵒᵖ = ⟪x, star a • y⟫_Bᵐᵒᵖ)
    (a : ι → A) (b : ι → B) (x : ι → E)
    (ha : ∑ i, a i * star (a i) = 1)
    (hb : ∑ i, star (b i) * b i = 1)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) :
    ‖∑ i, MulOpposite.op (b i) • (a i • x i)‖ ≤ M := by
  classical
  have hsum : (∑ i, MulOpposite.op (b i) • (a i • x i)) =
      ∑ i, a i • (MulOpposite.op (b i) • x i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (smul_comm (a i) (MulOpposite.op (b i)) (x i)).symm
  rw [hsum]
  exact cstarModule_bimodule_norm_le hAdj a b x ha hb hM hx

end NativeRightModule

section ConvexBall

variable {A B E : Type*}
  [Ring A] [StarRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Module Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E] [Module A E]

/-- The paper's central closed-ball conclusion as the actual set closure
property, for native C*-modules with an adjointable unital left action. -/
theorem isBimoduleConvex_closedBall
    (hAdj : ∀ (a : A) (x y : E),
      ⟪a • x, y⟫_Bᵐᵒᵖ = ⟪x, star a • y⟫_Bᵐᵒᵖ)
    {r : ℝ} (hr : 0 ≤ r) :
    IsBimoduleConvex A B (Metric.closedBall (0 : E) r) := by
  intro n a b x ha hb hx
  have hnorm : ∀ i, ‖x i‖ ≤ r := by
    intro i
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx i
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    cstarModule_bimodule_norm_le hAdj a b x ha hb hr hnorm

end ConvexBall

end InfoGeometry.OperatorAlgebra
