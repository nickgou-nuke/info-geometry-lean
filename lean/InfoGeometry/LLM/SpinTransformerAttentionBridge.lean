/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Contracting
import InfoGeometry.LLM.SphericalVMFExponentialFamily
import InfoGeometry.LLM.SphericalVMFFieldDerivatives
set_option autoImplicit false

/-!
# Finite query-key attention fields and spherical vMF response

This owner connects finite softmax attention to the existing spherical vMF
response. It proves stochastic/value-field bounds and a conditional contraction
theorem for variable query-key attention on the unit-ball configuration space.
-/

noncomputable section

open BigOperators
open Filter
open scoped RealInnerProductSpace Topology

namespace InfoGeometry.LLM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {N : Type*} [Fintype N]

/-- Query-key compatibility score at a pair of finite token positions. -/
def transformerAttentionScore (βA : ℝ) (WQ WK : E →L[ℝ] E)
    (x : N → E) (i j : N) : ℝ :=
  βA * ⟪WQ (x i), WK (x j)⟫

/-- On token configurations in the unit ball, query-key logits vary at most
twice the product of the query/key operator norms times the uniform token
displacement. The two terms account separately for moving the query and key. -/
theorem abs_transformerAttentionScore_sub_le
    (βA : ℝ) (WQ WK : E →L[ℝ] E) (x y : N → E) (i j : N)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ k, ‖x k‖ ≤ 1) (hy : ∀ k, ‖y k‖ ≤ 1)
    (hxy : ∀ k, ‖x k - y k‖ ≤ δ) :
    |transformerAttentionScore βA WQ WK x i j -
      transformerAttentionScore βA WQ WK y i j| ≤
        2 * |βA| * ‖WQ‖ * ‖WK‖ * δ := by
  have hsplit :
      ⟪WQ (x i), WK (x j)⟫ - ⟪WQ (y i), WK (y j)⟫ =
        ⟪WQ (x i) - WQ (y i), WK (x j)⟫ +
          ⟪WQ (y i), WK (x j) - WK (y j)⟫ := by
    rw [inner_sub_left, inner_sub_right]
    abel
  have hquery : ‖WQ (x i) - WQ (y i)‖ ≤ ‖WQ‖ * δ := by
    rw [← map_sub]
    exact (WQ.le_opNorm (x i - y i)).trans
      (mul_le_mul_of_nonneg_left (hxy i) (norm_nonneg WQ))
  have hkey : ‖WK (x j) - WK (y j)‖ ≤ ‖WK‖ * δ := by
    rw [← map_sub]
    exact (WK.le_opNorm (x j - y j)).trans
      (mul_le_mul_of_nonneg_left (hxy j) (norm_nonneg WK))
  have hqueryArg : ‖WK (x j)‖ ≤ ‖WK‖ := by
    calc
      ‖WK (x j)‖ ≤ ‖WK‖ * ‖x j‖ := WK.le_opNorm _
      _ ≤ ‖WK‖ * 1 := mul_le_mul_of_nonneg_left (hx j) (norm_nonneg WK)
      _ = ‖WK‖ := mul_one _
  have hkeyArg : ‖WQ (y i)‖ ≤ ‖WQ‖ := by
    calc
      ‖WQ (y i)‖ ≤ ‖WQ‖ * ‖y i‖ := WQ.le_opNorm _
      _ ≤ ‖WQ‖ * 1 := mul_le_mul_of_nonneg_left (hy i) (norm_nonneg WQ)
      _ = ‖WQ‖ := mul_one _
  have hinner1 := abs_real_inner_le_norm
    (WQ (x i) - WQ (y i)) (WK (x j))
  have hinner2 := abs_real_inner_le_norm
    (WQ (y i)) (WK (x j) - WK (y j))
  rw [transformerAttentionScore, transformerAttentionScore, ← mul_sub,
    hsplit, abs_mul]
  calc
    |βA| * |⟪WQ (x i) - WQ (y i), WK (x j)⟫ +
        ⟪WQ (y i), WK (x j) - WK (y j)⟫|
      ≤ |βA| * (‖WQ (x i) - WQ (y i)‖ * ‖WK (x j)‖ +
          ‖WQ (y i)‖ * ‖WK (x j) - WK (y j)‖) := by
        exact mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add hinner1 hinner2))
          (abs_nonneg βA)
    _ ≤ |βA| * (‖WQ‖ * δ * ‖WK‖ + ‖WQ‖ * (‖WK‖ * δ)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg βA)
        apply add_le_add
        · calc
            ‖WQ (x i) - WQ (y i)‖ * ‖WK (x j)‖ ≤
                (‖WQ‖ * δ) * ‖WK (x j)‖ :=
                  mul_le_mul_of_nonneg_right hquery (norm_nonneg _)
            _ ≤ (‖WQ‖ * δ) * ‖WK‖ :=
                  mul_le_mul_of_nonneg_left hqueryArg
                    (mul_nonneg (norm_nonneg _) hδ)
            _ = ‖WQ‖ * δ * ‖WK‖ := rfl
        · calc
            ‖WQ (y i)‖ * ‖WK (x j) - WK (y j)‖ ≤
                ‖WQ‖ * ‖WK (x j) - WK (y j)‖ :=
                  mul_le_mul_of_nonneg_right hkeyArg (norm_nonneg _)
            _ ≤ ‖WQ‖ * (‖WK‖ * δ) :=
                  mul_le_mul_of_nonneg_left hkey (norm_nonneg _)
    _ = 2 * |βA| * ‖WQ‖ * ‖WK‖ * δ := by ring

/-- The positive softmax normalizer in one query row. -/
def transformerAttentionNormalizer (βA : ℝ) (WQ WK : E →L[ℝ] E)
    (x : N → E) (i : N) : ℝ :=
  ∑ j : N, Real.exp (transformerAttentionScore βA WQ WK x i j)

/-- Query-key softmax attention weight, normalized independently in each row. -/
def transformerAttentionWeight (βA : ℝ) (WQ WK : E →L[ℝ] E)
    (x : N → E) (i j : N) : ℝ :=
  Real.exp (transformerAttentionScore βA WQ WK x i j) /
    transformerAttentionNormalizer βA WQ WK x i

section RowStochastic

variable [Nonempty N]

theorem transformerAttentionNormalizer_pos (βA : ℝ) (WQ WK : E →L[ℝ] E)
    (x : N → E) (i : N) :
    0 < transformerAttentionNormalizer βA WQ WK x i := by
  unfold transformerAttentionNormalizer
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

theorem transformerAttentionWeight_pos (βA : ℝ) (WQ WK : E →L[ℝ] E)
    (x : N → E) (i j : N) :
    0 < transformerAttentionWeight βA WQ WK x i j := by
  unfold transformerAttentionWeight
  exact div_pos (Real.exp_pos _) (transformerAttentionNormalizer_pos βA WQ WK x i)

/-- Every query row of the softmax attention matrix sums to one. -/
theorem transformerAttentionWeight_sum (βA : ℝ) (WQ WK : E →L[ℝ] E)
    (x : N → E) (i : N) :
    (∑ j : N, transformerAttentionWeight βA WQ WK x i j) = 1 := by
  unfold transformerAttentionWeight
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (transformerAttentionNormalizer_pos βA WQ WK x i))

/-- A uniform perturbation of finite logits changes their softmax row in
`ℓ¹` by at most `2 * (exp (2 * D) - 1)`. This is a nonlinear modulus; it
does not assert a global linear Lipschitz bound. -/
private theorem softmaxRow_l1_perturbation_bound
    (s t : N → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hscore : ∀ j, |s j - t j| ≤ D) :
    (∑ j : N, |Real.exp (s j) / (∑ k, Real.exp (s k)) -
      Real.exp (t j) / (∑ k, Real.exp (t k))|) ≤
        2 * (Real.exp (2 * D) - 1) := by
  let Zs : ℝ := ∑ j : N, Real.exp (s j)
  let Zt : ℝ := ∑ j : N, Real.exp (t j)
  let ps : N → ℝ := fun j => Real.exp (s j) / Zs
  let pt : N → ℝ := fun j => Real.exp (t j) / Zt
  have hZs : 0 < Zs := by
    dsimp [Zs]
    exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hZt : 0 < Zt := by
    dsimp [Zt]
    exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  have hps_pos (j : N) : 0 < ps j := by
    dsimp [ps]
    exact div_pos (Real.exp_pos _) hZs
  have hpt_pos (j : N) : 0 < pt j := by
    dsimp [pt]
    exact div_pos (Real.exp_pos _) hZt
  have hps_sum : ∑ j : N, ps j = 1 := by
    dsimp [ps]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZs)
  have hpt_sum : ∑ j : N, pt j = 1 := by
    dsimp [pt]
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZt)
  have hexp_st (j : N) : Real.exp (s j) ≤ Real.exp D * Real.exp (t j) := by
    have h := (abs_le.mp (hscore j)).2
    calc
      Real.exp (s j) ≤ Real.exp (t j + D) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp D * Real.exp (t j) := by rw [Real.exp_add]; ring
  have hexp_ts (j : N) : Real.exp (t j) ≤ Real.exp D * Real.exp (s j) := by
    have h := (abs_le.mp (hscore j)).1
    calc
      Real.exp (t j) ≤ Real.exp (s j + D) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp D * Real.exp (s j) := by rw [Real.exp_add]; ring
  have hZ_st : Zs ≤ Real.exp D * Zt := by
    calc
      Zs = ∑ j : N, Real.exp (s j) := rfl
      _ ≤ ∑ j : N, Real.exp D * Real.exp (t j) :=
        Finset.sum_le_sum (fun j _ => hexp_st j)
      _ = Real.exp D * Zt := by simp [Zt, Finset.mul_sum]
  have hZ_ts : Zt ≤ Real.exp D * Zs := by
    calc
      Zt = ∑ j : N, Real.exp (t j) := rfl
      _ ≤ ∑ j : N, Real.exp D * Real.exp (s j) :=
        Finset.sum_le_sum (fun j _ => hexp_ts j)
      _ = Real.exp D * Zs := by simp [Zs, Finset.mul_sum]
  have hexp_twice : Real.exp D * Real.exp D = Real.exp (2 * D) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hratio_st (j : N) : ps j ≤ Real.exp (2 * D) * pt j := by
    have hcross : Real.exp (s j) * Zt ≤
        (Real.exp (2 * D) * Real.exp (t j)) * Zs := by
      calc
        Real.exp (s j) * Zt ≤
            (Real.exp D * Real.exp (t j)) * Zt :=
              mul_le_mul_of_nonneg_right (hexp_st j) (le_of_lt hZt)
        _ ≤ (Real.exp D * Real.exp (t j)) * (Real.exp D * Zs) :=
              mul_le_mul_of_nonneg_left hZ_ts
                (mul_nonneg (Real.exp_pos D).le (Real.exp_pos _).le)
        _ = (Real.exp (2 * D) * Real.exp (t j)) * Zs := by
              rw [← hexp_twice]
              ring
    have hfrac := (div_le_div_iff₀ hZs hZt).2 hcross
    simpa [ps, pt, mul_div_assoc] using hfrac
  have hratio_ts (j : N) : pt j ≤ Real.exp (2 * D) * ps j := by
    have hcross : Real.exp (t j) * Zs ≤
        (Real.exp (2 * D) * Real.exp (s j)) * Zt := by
      calc
        Real.exp (t j) * Zs ≤
            (Real.exp D * Real.exp (s j)) * Zs :=
              mul_le_mul_of_nonneg_right (hexp_ts j) (le_of_lt hZs)
        _ ≤ (Real.exp D * Real.exp (s j)) * (Real.exp D * Zt) :=
              mul_le_mul_of_nonneg_left hZ_st
                (mul_nonneg (Real.exp_pos D).le (Real.exp_pos _).le)
        _ = (Real.exp (2 * D) * Real.exp (s j)) * Zt := by
              rw [← hexp_twice]
              ring
    have hfrac := (div_le_div_iff₀ hZt hZs).2 hcross
    simpa [ps, pt, mul_div_assoc] using hfrac
  have hpoint (j : N) : |ps j - pt j| ≤
      (Real.exp (2 * D) - 1) * (ps j + pt j) := by
    have hfactor : 0 ≤ Real.exp (2 * D) - 1 := by
      have h := Real.exp_le_exp.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hD)
      have h' : (1 : ℝ) ≤ Real.exp (2 * D) := by simpa using h
      linarith
    apply abs_le.mpr
    constructor
    · have h₂ : pt j - ps j ≤ (Real.exp (2 * D) - 1) * ps j := by
        nlinarith [hratio_ts j]
      calc
        -((Real.exp (2 * D) - 1) * (ps j + pt j)) =
            -(Real.exp (2 * D) - 1) * ps j -
              (Real.exp (2 * D) - 1) * pt j := by ring
        _ ≤ -(Real.exp (2 * D) - 1) * ps j := by
              have hnonneg := mul_nonneg hfactor (le_of_lt (hpt_pos j))
              linarith
        _ ≤ ps j - pt j := by linarith
    · have h₁ : ps j - pt j ≤ (Real.exp (2 * D) - 1) * pt j := by
        nlinarith [hratio_st j]
      calc
        ps j - pt j ≤ (Real.exp (2 * D) - 1) * pt j := h₁
        _ ≤ (Real.exp (2 * D) - 1) * (ps j + pt j) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (le_of_lt (hps_pos j))) hfactor
  calc
    (∑ j : N, |Real.exp (s j) / (∑ k, Real.exp (s k)) -
      Real.exp (t j) / (∑ k, Real.exp (t k))|) =
        ∑ j : N, |ps j - pt j| := by simp [ps, pt, Zs, Zt]
    _ ≤ ∑ j : N, (Real.exp (2 * D) - 1) * (ps j + pt j) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = 2 * (Real.exp (2 * D) - 1) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hps_sum, hpt_sum]
      ring

/-- A uniform token perturbation controls the `ℓ¹` change in one query-key
softmax row. The displayed modulus retains the exponential dependence on the
logit sensitivity, so this estimate alone is not a contraction theorem. -/
theorem transformerAttentionWeight_l1_sub_le
    (βA : ℝ) (WQ WK : E →L[ℝ] E) (x y : N → E) (i : N)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ k, ‖x k‖ ≤ 1) (hy : ∀ k, ‖y k‖ ≤ 1)
    (hxy : ∀ k, ‖x k - y k‖ ≤ δ) :
    (∑ j : N, |transformerAttentionWeight βA WQ WK x i j -
      transformerAttentionWeight βA WQ WK y i j|) ≤
        2 * (Real.exp (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1) := by
  let D : ℝ := 2 * |βA| * ‖WQ‖ * ‖WK‖ * δ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hscore (j : N) :
      |transformerAttentionScore βA WQ WK x i j -
        transformerAttentionScore βA WQ WK y i j| ≤ D := by
    dsimp [D]
    exact abs_transformerAttentionScore_sub_le βA WQ WK x y i j δ hδ hx hy hxy
  have hrow := softmaxRow_l1_perturbation_bound
    (fun j => transformerAttentionScore βA WQ WK x i j)
    (fun j => transformerAttentionScore βA WQ WK y i j) D hD hscore
  have hweights :
      (∑ j : N, |transformerAttentionWeight βA WQ WK x i j -
        transformerAttentionWeight βA WQ WK y i j|) ≤
        2 * (Real.exp (2 * D) - 1) := by
    simpa [transformerAttentionWeight, transformerAttentionNormalizer,
      transformerAttentionScore] using hrow
  have harg : 2 * D = 4 * |βA| * ‖WQ‖ * ‖WK‖ * δ := by
    dsimp [D]
    ring
  calc
    _ ≤ 2 * (Real.exp (2 * D) - 1) := hweights
    _ = 2 * (Real.exp (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1) := by rw [← harg]

/-- The value-aggregated field produced at query position `i`. -/
def transformerAttentionField (βA : ℝ) (WQ WK WV : E →L[ℝ] E)
    (x : N → E) (i : N) : E :=
  ∑ j : N, transformerAttentionWeight βA WQ WK x i j • WV (x j)

/-- Convexity of row-softmax attention bounds its field by the value operator
norm whenever every input token lies in the closed unit ball. -/
theorem norm_transformerAttentionField_le_valueOperatorNorm
    (βA : ℝ) (WQ WK WV : E →L[ℝ] E) (x : N → E) (i : N)
    (hx : ∀ j, ‖x j‖ ≤ 1) :
    ‖transformerAttentionField βA WQ WK WV x i‖ ≤ ‖WV‖ := by
  unfold transformerAttentionField
  calc
    ‖∑ j : N, transformerAttentionWeight βA WQ WK x i j • WV (x j)‖
        ≤ ∑ j : N, ‖transformerAttentionWeight βA WQ WK x i j • WV (x j)‖ :=
          norm_sum_le _ _
    _ = ∑ j : N, transformerAttentionWeight βA WQ WK x i j * ‖WV (x j)‖ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
            (le_of_lt (transformerAttentionWeight_pos βA WQ WK x i j))]
    _ ≤ ∑ j : N, transformerAttentionWeight βA WQ WK x i j * ‖WV‖ := by
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left
          · calc ‖WV (x j)‖ ≤ ‖WV‖ * ‖x j‖ := WV.le_opNorm (x j)
              _ ≤ ‖WV‖ * 1 := mul_le_mul_of_nonneg_left (hx j) (norm_nonneg WV)
              _ = ‖WV‖ := mul_one _
          · exact (le_of_lt (transformerAttentionWeight_pos βA WQ WK x i j))
    _ = ‖WV‖ := by
          rw [← Finset.sum_mul, transformerAttentionWeight_sum]
          simp

/-- Changing both query-key weights and value vectors changes the aggregated
field by a nonlinear modulus. The softmax term is measured in row `ℓ¹`; the
second term accounts for moving the values. This estimate is not by itself a
global linear contraction bound. -/
theorem norm_transformerAttentionField_sub_le
    (βA : ℝ) (WQ WK WV : E →L[ℝ] E) (x y : N → E) (i : N)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ j, ‖x j‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hxy : ∀ j, ‖x j - y j‖ ≤ δ) :
    ‖transformerAttentionField βA WQ WK WV x i -
      transformerAttentionField βA WQ WK WV y i‖ ≤
        ‖WV‖ * (δ + 2 * (Real.exp
          (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1)) := by
  let ax : N → ℝ := fun j => transformerAttentionWeight βA WQ WK x i j
  let ay : N → ℝ := fun j => transformerAttentionWeight βA WQ WK y i j
  have hdecomp (j : N) :
      ax j • WV (x j) - ay j • WV (y j) =
        (ax j - ay j) • WV (x j) + ay j • WV (x j - y j) := by
    rw [sub_smul, map_sub WV, smul_sub]
    abel
  have hterm (j : N) :
      ‖ax j • WV (x j) - ay j • WV (y j)‖ ≤
        ‖WV‖ * (|ax j - ay j| + ay j * δ) := by
    calc
      ‖ax j • WV (x j) - ay j • WV (y j)‖ =
          ‖(ax j - ay j) • WV (x j) + ay j • WV (x j - y j)‖ := by
            rw [hdecomp j]
      _ ≤ ‖(ax j - ay j) • WV (x j)‖ +
          ‖ay j • WV (x j - y j)‖ := norm_add_le _ _
      _ = |ax j - ay j| * ‖WV (x j)‖ + ay j * ‖WV (x j - y j)‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (le_of_lt (transformerAttentionWeight_pos βA WQ WK y i j))]
    have hVx : ‖WV (x j)‖ ≤ ‖WV‖ := by
      calc ‖WV (x j)‖ ≤ ‖WV‖ * ‖x j‖ := WV.le_opNorm _
        _ ≤ ‖WV‖ * 1 := mul_le_mul_of_nonneg_left (hx j) (norm_nonneg WV)
        _ = ‖WV‖ := mul_one _
    have hVdiff : ‖WV (x j - y j)‖ ≤ ‖WV‖ * δ := by
      calc ‖WV (x j - y j)‖ ≤ ‖WV‖ * ‖x j - y j‖ := WV.le_opNorm _
        _ ≤ ‖WV‖ * δ := mul_le_mul_of_nonneg_left (hxy j) (norm_nonneg WV)
    have hax : 0 ≤ ay j := le_of_lt (transformerAttentionWeight_pos βA WQ WK y i j)
    calc
      |ax j - ay j| * ‖WV (x j)‖ + ay j * ‖WV (x j - y j)‖
          ≤ |ax j - ay j| * ‖WV‖ + ay j * (‖WV‖ * δ) := by
            gcongr
      _ = ‖WV‖ * (|ax j - ay j| + ay j * δ) := by ring
  have hrow := transformerAttentionWeight_l1_sub_le
    βA WQ WK x y i δ hδ hx hy hxy
  have hsumAy : ∑ j : N, ay j = 1 := by
    dsimp [ay]
    exact transformerAttentionWeight_sum βA WQ WK y i
  calc
    ‖transformerAttentionField βA WQ WK WV x i -
        transformerAttentionField βA WQ WK WV y i‖
      = ‖∑ j : N, (ax j • WV (x j) - ay j • WV (y j))‖ := by
          simp only [transformerAttentionField]
          rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ j : N, ‖ax j • WV (x j) - ay j • WV (y j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : N, ‖WV‖ * (|ax j - ay j| + ay j * δ) :=
          Finset.sum_le_sum (fun j _ => hterm j)
    _ = ‖WV‖ * ((∑ j : N, |ax j - ay j|) + δ) := by
          calc
            ∑ j : N, ‖WV‖ * (|ax j - ay j| + ay j * δ) =
                ‖WV‖ * ∑ j : N, (|ax j - ay j| + ay j * δ) := by
                  rw [← Finset.mul_sum]
            _ = ‖WV‖ * ((∑ j : N, |ax j - ay j|) + δ) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumAy]
                  ring
    _ ≤ ‖WV‖ * (2 * (Real.exp
          (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1) + δ) := by
          gcongr
    _ = ‖WV‖ * (δ + 2 * (Real.exp
          (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1)) := by ring

end RowStochastic

/-- Value aggregation with a fixed, possibly signed kernel.  Unlike the
query-key softmax above, this kernel is independent of the current tokens. -/
def fixedKernelAttentionField (K : N → N → ℝ) (WV : E →L[ℝ] E)
    (x : N → E) (i : N) : E :=
  ∑ j : N, K i j • WV (x j)

/-- The linear field map is Lipschitz in the token sup bound, with constant the
value-operator norm times the absolute row-sum bound. This is the field-side
estimate needed for a fixed-kernel contraction argument. -/
theorem norm_fixedKernelAttentionField_sub_le
    (K : N → N → ℝ) (WV : E →L[ℝ] E) (x y : N → E) (i : N)
    (B δ : ℝ) (hB : ∑ j : N, |K i j| ≤ B)
    (hδ : 0 ≤ δ) (hxy : ∀ j, ‖x j - y j‖ ≤ δ) :
    ‖fixedKernelAttentionField K WV x i -
      fixedKernelAttentionField K WV y i‖ ≤ ‖WV‖ * B * δ := by
  rw [fixedKernelAttentionField, fixedKernelAttentionField]
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub, ← map_sub]
  have hsum :
      ‖∑ j : N, K i j • WV (x j - y j)‖ ≤
        ∑ j : N, ‖K i j • WV (x j - y j)‖ := norm_sum_le _ _
  refine le_trans hsum ?_
  calc
    (∑ j : N, ‖K i j • WV (x j - y j)‖)
        = ∑ j : N, |K i j| * ‖WV (x j - y j)‖ := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : N, |K i j| * (‖WV‖ * δ) := by
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left
          · calc ‖WV (x j - y j)‖ ≤ ‖WV‖ * ‖x j - y j‖ := WV.le_opNorm _
              _ ≤ ‖WV‖ * δ := mul_le_mul_of_nonneg_left (hxy j) (norm_nonneg WV)
          · exact abs_nonneg _
    _ = (∑ j : N, |K i j|) * (‖WV‖ * δ) := by rw [Finset.sum_mul]
    _ ≤ B * (‖WV‖ * δ) := by
          exact mul_le_mul_of_nonneg_right hB (mul_nonneg (norm_nonneg WV) hδ)
    _ = ‖WV‖ * B * δ := by ring

section VMFConnection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]
variable (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]

/-- Configurations whose tokens lie in the closed unit ball. -/
abbrev UnitBallConfig (N : Type*) [Fintype N] (E : Type*)
    [NormedAddCommGroup E] := {x : N → E // ∀ i, ‖x i‖ ≤ 1}

section UnitBallComplete

instance unitBallConfig_completeSpace [Finite N] :
    CompleteSpace (UnitBallConfig N E) := by
  let s : Set (N → E) := {x | ∀ i, ‖x i‖ ≤ 1}
  have hs_eq : s = ⋂ i : N, {x : N → E | ‖x i‖ ≤ 1} := by
    ext x
    simp [s]
  have hs : IsClosed s := by
    rw [hs_eq]
    exact isClosed_iInter (fun i =>
      isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const)
  change CompleteSpace s
  exact hs.completeSpace_coe

end UnitBallComplete

/-- Query-key softmax followed by the spherical vMF response. This is the
variable-attention mean-field map, with its input configurations made explicit. -/
noncomputable def transformerAttentionVMFUpdate
    (β βA : ℝ) (WQ WK WV : E →L[ℝ] E) (x : N → E) : N → E :=
  fun i => SphericalVMF.vmfResponse μ β
    (transformerAttentionField βA WQ WK WV x i)

/-- The variable-attention vMF map inherits the field's nonlinear perturbation
modulus. A strict contraction still requires a separate parameter bound that
linearizes this modulus on the chosen configuration domain. -/
theorem norm_transformerAttentionVMFUpdate_apply_sub_le
    [Nonempty N]
    (β βA : ℝ) (WQ WK WV : E →L[ℝ] E) (x y : N → E) (i : N)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ j, ‖x j‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1)
    (hxy : ∀ j, ‖x j - y j‖ ≤ δ) :
    ‖transformerAttentionVMFUpdate μ β βA WQ WK WV x i -
      transformerAttentionVMFUpdate μ β βA WQ WK WV y i‖ ≤
        |β| * ‖WV‖ * (δ + 2 * (Real.exp
          (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1)) := by
  calc
    _ ≤ |β| * ‖transformerAttentionField βA WQ WK WV x i -
        transformerAttentionField βA WQ WK WV y i‖ :=
          SphericalVMF.norm_vmfResponse_sub_le μ β _ _
    _ ≤ |β| * (‖WV‖ * (δ + 2 * (Real.exp
          (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1))) :=
          mul_le_mul_of_nonneg_left
            (norm_transformerAttentionField_sub_le βA WQ WK WV x y i δ
              hδ hx hy hxy) (abs_nonneg β)
    _ = |β| * ‖WV‖ * (δ + 2 * (Real.exp
          (4 * |βA| * ‖WQ‖ * ‖WK‖ * δ) - 1)) := by ring

/-- On unit-ball configurations, a small query/key sensitivity bound
linearizes the softmax perturbation modulus. -/
theorem norm_transformerAttentionVMFUpdate_sub_le_of_smallSensitivity
    [Nonempty N]
    (β βA : ℝ) (WQ WK WV : E →L[ℝ] E) (x y : N → E)
    (hc : |βA| * ‖WQ‖ * ‖WK‖ ≤ (1 / 8 : ℝ))
    (hx : ∀ j, ‖x j‖ ≤ 1) (hy : ∀ j, ‖y j‖ ≤ 1) :
    ‖transformerAttentionVMFUpdate μ β βA WQ WK WV x -
      transformerAttentionVMFUpdate μ β βA WQ WK WV y‖ ≤
        (|β| * ‖WV‖ * (1 + 16 * (|βA| * ‖WQ‖ * ‖WK‖))) * ‖x - y‖ := by
  let c : ℝ := |βA| * ‖WQ‖ * ‖WK‖
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hxy (j : N) : ‖x j - y j‖ ≤ ‖x - y‖ := by
    have hpi := (pi_norm_le_iff_of_nonempty (f := x - y)
      (r := ‖x - y‖)).mp le_rfl
    simpa using hpi j
  apply (pi_norm_le_iff_of_nonempty
    (f := transformerAttentionVMFUpdate μ β βA WQ WK WV x -
      transformerAttentionVMFUpdate μ β βA WQ WK WV y)
    (r := (|β| * ‖WV‖ * (1 + 16 * c)) * ‖x - y‖)).2
  intro i
  let δ : ℝ := ‖x - y‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have harg0 : 0 ≤ 4 * c * δ := by positivity
  have hnormx : ‖x‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonempty (f := x) (r := 1)).2 hx
  have hnormy : ‖y‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonempty (f := y) (r := 1)).2 hy
  have harg1 : 4 * c * δ ≤ 1 := by
    dsimp [δ]
    nlinarith [hc, hnormx, hnormy, norm_sub_le x y]
  have hexp : Real.exp (4 * c * δ) - 1 ≤ 2 * (4 * c * δ) := by
    have h := Real.abs_exp_sub_one_le (x := 4 * c * δ) (by
      rw [abs_of_nonneg harg0]
      exact harg1)
    have hnonneg : 0 ≤ Real.exp (4 * c * δ) - 1 := by
      have h' : (1 : ℝ) ≤ Real.exp (4 * c * δ) := Real.one_le_exp harg0
      linarith
    have habs : |Real.exp (4 * c * δ) - 1| =
        Real.exp (4 * c * δ) - 1 := abs_of_nonneg hnonneg
    rw [habs] at h
    exact h.trans_eq (by rw [abs_of_nonneg harg0])
  have hmodulus : δ + 2 * (Real.exp (4 * c * δ) - 1) ≤
      (1 + 16 * c) * δ := by nlinarith [hexp]
  have hpoint := norm_transformerAttentionVMFUpdate_apply_sub_le
    μ β βA WQ WK WV x y i δ hδ hx hy (fun j => by simpa [δ] using hxy j)
  have hargEq : 4 * |βA| * ‖WQ‖ * ‖WK‖ * δ = 4 * c * δ := by
    dsimp [c]
    ring
  calc
    ‖transformerAttentionVMFUpdate μ β βA WQ WK WV x i -
        transformerAttentionVMFUpdate μ β βA WQ WK WV y i‖
      ≤ |β| * ‖WV‖ * (δ + 2 * (Real.exp (4 * c * δ) - 1)) := by
        simpa [hargEq] using hpoint
    _ ≤ |β| * ‖WV‖ * ((1 + 16 * c) * δ) :=
      mul_le_mul_of_nonneg_left hmodulus
        (mul_nonneg (abs_nonneg β) (norm_nonneg WV))
    _ = (|β| * ‖WV‖ * (1 + 16 * c)) * δ := by ring

/-- The variable softmax/vMF update restricted to unit-ball configurations;
the response bound makes this a self-map. -/
noncomputable def unitBallTransformerAttentionVMFUpdate
    [Nonempty N]
    (β βA : ℝ) (WQ WK WV : E →L[ℝ] E) :
    UnitBallConfig N E → UnitBallConfig N E := fun x =>
  ⟨transformerAttentionVMFUpdate μ β βA WQ WK WV x.1,
    fun i => SphericalVMF.norm_vmfResponse_le_one μ β
      (transformerAttentionField βA WQ WK WV x.1 i)⟩

/-- The variable query-key attention map has a Banach fixed point on the
complete unit-ball configuration space under an explicit sufficient
small-sensitivity condition. -/
theorem unitBallTransformerAttentionVMFUpdate_exists_fixedPoint
    [Nonempty N]
    (β βA : ℝ) (WQ WK WV : E →L[ℝ] E)
    (hc : |βA| * ‖WQ‖ * ‖WK‖ ≤ (1 / 8 : ℝ))
    (hcontract : |β| * ‖WV‖ *
      (1 + 16 * (|βA| * ‖WQ‖ * ‖WK‖)) < 1)
    (x₀ : UnitBallConfig N E) :
    ∃ x : UnitBallConfig N E,
      Function.IsFixedPt (unitBallTransformerAttentionVMFUpdate μ β βA WQ WK WV) x ∧
      Tendsto (fun n =>
        (unitBallTransformerAttentionVMFUpdate μ β βA WQ WK WV)^[n] x₀)
        atTop (𝓝 x) ∧
      ∀ y, Function.IsFixedPt
        (unitBallTransformerAttentionVMFUpdate μ β βA WQ WK WV) y → y = x := by
  let T : UnitBallConfig N E → UnitBallConfig N E :=
    unitBallTransformerAttentionVMFUpdate (N := N) μ β βA WQ WK WV
  let L : ℝ := |β| * ‖WV‖ *
    (1 + 16 * (|βA| * ‖WQ‖ * ‖WK‖))
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hT : ContractingWith (Real.toNNReal L) T := by
    constructor
    · rw [Real.toNNReal_lt_one]
      exact hcontract
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      have h := norm_transformerAttentionVMFUpdate_sub_le_of_smallSensitivity
        (μ := μ) β βA WQ WK WV x.1 y.1 hc x.2 y.2
      simpa [T, L, unitBallTransformerAttentionVMFUpdate,
        Subtype.dist_eq, dist_eq_norm,
        Real.toNNReal_of_nonneg hL0] using h
  rcases hT.exists_fixedPoint x₀ (edist_ne_top _ _) with
    ⟨x, hfix, hconv, _⟩
  exact ⟨x, hfix, hconv, fun y hy => (hT.fixedPoint_unique' hfix hy).symm⟩

/-- The fixed-kernel spherical mean-field update.  The attention kernel is
independent of the current token configuration; each output token is the vMF
response to its value-aggregated field. -/
noncomputable def fixedKernelVMFUpdate (K : N → N → ℝ) (WV : E →L[ℝ] E)
    (β : ℝ) (x : N → E) : N → E :=
  fun i => SphericalVMF.vmfResponse μ β (fixedKernelAttentionField K WV x i)

/-- A fixed-kernel vMF update is Lipschitz at each token with respect to any
uniform bound on the input token differences. -/
theorem norm_fixedKernelVMFUpdate_apply_sub_le
    (K : N → N → ℝ) (WV : E →L[ℝ] E) (β : ℝ) (x y : N → E) (i : N)
    (B δ : ℝ) (hB : ∑ j : N, |K i j| ≤ B)
    (hδ : 0 ≤ δ) (hxy : ∀ j, ‖x j - y j‖ ≤ δ) :
    ‖fixedKernelVMFUpdate μ K WV β x i -
      fixedKernelVMFUpdate μ K WV β y i‖ ≤ |β| * ‖WV‖ * B * δ := by
  calc
    ‖fixedKernelVMFUpdate μ K WV β x i -
        fixedKernelVMFUpdate μ K WV β y i‖
        ≤ |β| * ‖fixedKernelAttentionField K WV x i -
            fixedKernelAttentionField K WV y i‖ :=
          SphericalVMF.norm_vmfResponse_sub_le μ β _ _
    _ ≤ |β| * (‖WV‖ * B * δ) :=
          mul_le_mul_of_nonneg_left
            (norm_fixedKernelAttentionField_sub_le K WV x y i B δ hB hδ hxy)
            (abs_nonneg β)
    _ = |β| * ‖WV‖ * B * δ := by ring

/-- In the product sup norm on a finite token configuration, a fixed-kernel
vMF update is Lipschitz with constant `|β| ‖WV‖ B`, where `B` bounds every
absolute row sum of the kernel. -/
theorem norm_fixedKernelVMFUpdate_sub_le
    [Nonempty N] (K : N → N → ℝ) (WV : E →L[ℝ] E) (β : ℝ)
    (x y : N → E) (B : ℝ)
    (hB : ∀ i, ∑ j : N, |K i j| ≤ B) :
    ‖fixedKernelVMFUpdate μ K WV β x -
      fixedKernelVMFUpdate μ K WV β y‖ ≤
        (|β| * ‖WV‖ * B) * ‖x - y‖ := by
  have hinput (j : N) : ‖x j - y j‖ ≤ ‖x - y‖ := by
    have hpi := (pi_norm_le_iff_of_nonempty (f := x - y)
      (r := ‖x - y‖)).mp le_rfl
    simpa using hpi j
  apply (pi_norm_le_iff_of_nonempty
    (f := fixedKernelVMFUpdate μ K WV β x - fixedKernelVMFUpdate μ K WV β y)
    (r := (|β| * ‖WV‖ * B) * ‖x - y‖)).2
  intro i
  have hi := norm_fixedKernelVMFUpdate_apply_sub_le μ K WV β x y i B ‖x - y‖
    (hB i) (norm_nonneg _) hinput
  simpa using hi

/-- The fixed-kernel update is a genuine Mathlib contraction on the product
configuration space whenever its global Lipschitz constant is strictly less
than one. -/
theorem fixedKernelVMFUpdate_isContracting
    [Nonempty N] (K : N → N → ℝ) (WV : E →L[ℝ] E) (β : ℝ)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ i, ∑ j : N, |K i j| ≤ B)
    (hcontract : |β| * ‖WV‖ * B < 1) :
    ContractingWith (Real.toNNReal (|β| * ‖WV‖ * B))
      (fixedKernelVMFUpdate μ K WV β) := by
  constructor
  · rw [Real.toNNReal_lt_one]
    exact hcontract
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hxy := norm_fixedKernelVMFUpdate_sub_le μ K WV β x y B hB
    simpa [dist_eq_norm, Real.toNNReal_of_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg β) (norm_nonneg WV)) hB₀)] using hxy

/-- Every fixed-kernel vMF update satisfying the strict row-sum contraction
condition has a fixed configuration, by Mathlib's Banach fixed-point theorem
on the complete finite product of the token space. -/
theorem fixedKernelVMFUpdate_exists_fixedPoint
    [Nonempty N] (K : N → N → ℝ) (WV : E →L[ℝ] E) (β : ℝ)
    (B : ℝ) (hB₀ : 0 ≤ B) (hB : ∀ i, ∑ j : N, |K i j| ≤ B)
    (hcontract : |β| * ‖WV‖ * B < 1) (x₀ : N → E) :
    ∃ x, Function.IsFixedPt (fixedKernelVMFUpdate μ K WV β) x ∧
      Tendsto (fun n => (fixedKernelVMFUpdate μ K WV β)^[n] x₀) atTop (𝓝 x) ∧
      ∀ n, edist ((fixedKernelVMFUpdate μ K WV β)^[n] x₀) x ≤
        (edist x₀ (fixedKernelVMFUpdate μ K WV β x₀) *
          ENNReal.ofNNReal (Real.toNNReal (|β| * ‖WV‖ * B)) ^ n) /
            (1 - ENNReal.ofNNReal (Real.toNNReal (|β| * ‖WV‖ * B))) := by
  have hfixed := fixedKernelVMFUpdate_isContracting μ K WV β B hB₀ hB hcontract
  exact hfixed.exists_fixedPoint x₀ (edist_ne_top _ _)

/-- Applying the existing spherical vMF response to an attention field always
returns a vector in the closed unit ball. -/
theorem norm_vmfResponse_transformerAttentionField_le_one
    (β βA : ℝ) (WQ WK WV : E →L[ℝ] E) (x : N → E) (i : N) :
    ‖SphericalVMF.vmfResponse μ β
      (transformerAttentionField βA WQ WK WV x i)‖ ≤ 1 := by
  exact SphericalVMF.norm_vmfResponse_le_one μ β _

end VMFConnection

end InfoGeometry.LLM
