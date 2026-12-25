/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.FiveConsequencesSynthesis

open Matrix MeasureTheory
open scoped ComplexOrder

private theorem herm_dotProduct_im_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) (v : Fin 2 → ℂ) : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    calc star (star v ⬝ᵥ (M *ᵥ v))
        = ∑ i : Fin 2, ∑ j : Fin 2, star (M i j) * star (v j) * v i := by
            simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
              star_star, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 2, star (v j) * ∑ i : Fin 2, Mᴴ j i * v i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.conjTranspose_apply]; ring
      _ = star v ⬝ᵥ (M *ᵥ v) := by rw [hM.eq]; rfl
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  have h2 : (2 : ℝ) * (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr him.symm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

section Consequence1_BipartiteCutRankIncompleteness

def whiteCopySpider (d : ℕ) (i j k : Fin d) : ℝ :=
  if i = j ∧ j = k then 1 else 0

def threeWireSum (d : ℕ) (i j k : Fin d) : ℝ :=
  (if (i : ℕ) = 0 ∧ j = k ∧ (j : ℕ) ≠ 0 then 1 else 0) +
    (if (j : ℕ) = 0 ∧ k = i ∧ (k : ℕ) ≠ 0 then 1 else 0) +
    (if (k : ℕ) = 0 ∧ i = j ∧ (i : ℕ) ≠ 0 then 1 else 0)

def flattenX {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => T i jk.1 jk.2

def flattenY {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun j ki => T ki.2 j ki.1

def flattenZ {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) : Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun k ij => T ij.1 ij.2 k

private theorem rank_eq_of_rightInv {d : ℕ}
    (A : Matrix (Fin d) (Fin d × Fin d) ℝ) (B : Matrix (Fin d × Fin d) (Fin d) ℝ)
    (hAB : A * B = 1) : A.rank = d := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height A
  · have h := Matrix.rank_mul_le_left A B
    rw [hAB, Matrix.rank_one, Fintype.card_fin] at h
    exact h

theorem bipartite_cut_ranks_agree {d : ℕ} (hd : 2 ≤ d) :
    (flattenX (whiteCopySpider d)).rank = d ∧
      (flattenY (whiteCopySpider d)).rank = d ∧
      (flattenZ (whiteCopySpider d)).rank = d ∧
      (flattenX (threeWireSum d)).rank = d ∧
      (flattenY (threeWireSum d)).rank = d ∧
      (flattenZ (threeWireSum d)).rank = d := by
  let Bw : Matrix (Fin d × Fin d) (Fin d) ℝ := fun jk m => if jk = (m, m) then 1 else 0
  have hXw : flattenX (whiteCopySpider d) * Bw = 1 := by
    ext i m
    rw [Matrix.mul_apply, Finset.sum_eq_single (m, m)]
    · by_cases him : i = m
      · subst him; simp [flattenX, whiteCopySpider, Bw]
      · simp [flattenX, whiteCopySpider, Bw, him]
    · intro jk _ hjk; simp [Bw, hjk]
    · intro hm; exact absurd (Finset.mem_univ (m, m)) hm
  have hYXw : flattenY (whiteCopySpider d) = flattenX (whiteCopySpider d) := by
    ext j ki
    dsimp only [flattenY, flattenX, whiteCopySpider]
    exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨h2, h2.symm.trans h1.symm⟩,
      fun ⟨h1, h2⟩ => ⟨h2.symm.trans h1.symm, h1⟩⟩ rfl rfl
  have hZXw : flattenZ (whiteCopySpider d) = flattenX (whiteCopySpider d) := by
    ext k ij
    dsimp only [flattenZ, flattenX, whiteCopySpider]
    exact if_congr ⟨fun ⟨h1, h2⟩ => ⟨h2.symm.trans h1.symm, h1⟩,
      fun ⟨h1, h2⟩ => ⟨h2, h2.symm.trans h1.symm⟩⟩ rfl rfl
  have hrXw := rank_eq_of_rightInv _ Bw hXw
  let i₀ : Fin d := ⟨0, lt_of_lt_of_le (by decide) hd⟩
  let i₁ : Fin d := ⟨1, lt_of_lt_of_le (by decide) hd⟩
  let colMap : Fin d → Fin d × Fin d := fun m => if (m : ℕ) = 0 then (i₁, i₁) else (i₀, m)
  let Bu : Matrix (Fin d × Fin d) (Fin d) ℝ := fun jk m => if jk = colMap m then 1 else 0
  have hXu : flattenX (threeWireSum d) * Bu = 1 := by
    ext i m
    rw [Matrix.mul_apply, Finset.sum_eq_single (colMap m)]
    · simp only [Bu, ↓reduceIte, mul_one, flattenX]
      by_cases hm0 : (m : ℕ) = 0
      · have hm_eq : m = i₀ := Fin.ext hm0
        subst hm_eq
        have h0 : ((i₀ : Fin d) : ℕ) = 0 := rfl
        simp only [colMap, h0, ↓reduceIte, threeWireSum, i₁]
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = i₀ := Fin.ext hi0
          rw [hi_eq, Matrix.one_apply_eq]; norm_num [i₀]
        · rw [Matrix.one_apply_ne (fun h => hi0 (congrArg Fin.val h))]; simp [hi0]
      · simp only [colMap, hm0, ↓reduceIte, threeWireSum, i₀]
        by_cases him : i = m
        · subst him; rw [Matrix.one_apply_eq]; simp [hm0]
        · rw [Matrix.one_apply_ne him]; simp [hm0, Ne.symm him]
    · intro jk _ hjk; simp [Bu, hjk]
    · intro hm; exact absurd (Finset.mem_univ (colMap m)) hm
  have hcyc : ∀ a b c : Fin d, threeWireSum d b c a = threeWireSum d a b c := by
    intro a b c; unfold threeWireSum; ring
  have hYXu : flattenY (threeWireSum d) = flattenX (threeWireSum d) := by
    ext j ki
    dsimp only [flattenY, flattenX]
    exact (hcyc ki.1 ki.2 j).trans (hcyc j ki.1 ki.2)
  have hZYu : flattenZ (threeWireSum d) = flattenY (threeWireSum d) := by
    ext k ij
    dsimp only [flattenZ, flattenY]
    exact (hcyc ij.1 ij.2 k).symm
  have hrXu := rank_eq_of_rightInv _ Bu hXu
  exact ⟨hrXw, hYXw ▸ hrXw, hZXw ▸ hrXw, hrXu, hYXu ▸ hrXu, (hZYu.trans hYXu) ▸ hrXu⟩

def euclidNorm2 (v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

def proj2 (p : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  p 0 * Real.cos θ + p 1 * Real.sin θ

def triangleWidth (p₁ p₂ p₃ : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  max (proj2 p₁ θ) (max (proj2 p₂ θ) (proj2 p₃ θ)) -
    min (proj2 p₁ θ) (min (proj2 p₂ θ) (proj2 p₃ θ))

theorem cauchy_crofton_half_perimeter (p₁ p₂ p₃ : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ p₃ θ) =
      (1 / 2 : ℝ) * (euclidNorm2 (p₁ - p₂) + euclidNorm2 (p₂ - p₃) + euclidNorm2 (p₃ - p₁)) := by
  have hrange : ∀ a b c : ℝ,
      max a (max b c) - min a (min b c) = (1 / 2 : ℝ) * (|a - b| + |b - c| + |c - a|) := by
    intro a b c
    rcases le_total a b with hab | hba <;>
      rcases le_total b c with hbc | hcb <;>
      rcases le_total a c with hac | hca
    · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_left hab,
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    · have h1 : a = b := by linarith
      have h2 : b = c := by linarith
      subst h1; subst h2; simp
    · rw [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_left hac,
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_right hca,
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_right hba,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [max_eq_right hbc, max_eq_left hca, min_eq_left hbc, min_eq_right hba,
        abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · have h1 : a = b := by linarith
      have h2 : b = c := by linarith
      subst h1; subst h2; simp
    · rw [max_eq_left hcb, max_eq_left hba, min_eq_right hcb, min_eq_right hca,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  have hint_cos : (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) = 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : IntervalIntegrable (fun θ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
      (Real.continuous_cos.abs).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => |Real.cos θ|) volume (Real.pi / 2) Real.pi :=
      (Real.continuous_cos.abs).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hL : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
      have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by positivity)] at hθ
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hpi], hθ.2⟩)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _), Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    have hR : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) = 1 := by
      have hcongr : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) =
          ∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by linarith)] at hθ
        have hs : 0 ≤ Real.cos (Real.pi - θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hθ.2, hpi], by linarith [hθ.1, hθ.2, hpi]⟩
        have hc : Real.cos (Real.pi - θ) = -Real.cos θ := Real.cos_pi_sub θ
        exact abs_of_nonpos (by linarith)
      rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
          (Real.continuous_cos.intervalIntegrable _ _), Real.sin_pi, Real.sin_pi_div_two]
      norm_num
    rw [hL, hR]; norm_num
  have hint_vec : ∀ v : Fin 2 → ℝ, (∫ θ in (0 : ℝ)..Real.pi, |proj2 v θ|) = 2 * euclidNorm2 v := by
    intro v
    let z : ℂ := ⟨v 0, v 1⟩
    have hpolar := Complex.norm_mul_cos_add_sin_mul_I z
    have hre : ‖z‖ * Real.cos z.arg = v 0 := by
      have h := congrArg Complex.re hpolar
      simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        add_zero, zero_mul] at h
      exact h
    have him : ‖z‖ * Real.sin z.arg = v 1 := by
      have h := congrArg Complex.im hpolar
      simp only [z, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero,
        zero_mul, mul_one, zero_add] at h
      exact h
    have hnorm : ‖z‖ = euclidNorm2 v := by
      rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm]
      simp [z, euclidNorm2, Complex.normSq_apply, sq]
    have hfun : (fun θ : ℝ => |proj2 v θ|) = fun θ : ℝ => ‖z‖ * |Real.cos (θ - z.arg)| := by
      funext θ; unfold proj2; rw [← hre, ← him]
      have hc : ‖z‖ * Real.cos z.arg * Real.cos θ + ‖z‖ * Real.sin z.arg * Real.sin θ =
          ‖z‖ * Real.cos (θ - z.arg) := by rw [Real.cos_sub]; ring
      rw [hc, abs_mul, abs_of_nonneg (norm_nonneg z)]
    have hper : Function.Periodic (fun u : ℝ => |Real.cos u|) Real.pi := fun u => by
      dsimp; rw [Real.cos_add_pi, abs_neg]
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => |Real.cos u|) z.arg,
      show (0 : ℝ) - z.arg = -z.arg by ring,
      show Real.pi - z.arg = -z.arg + Real.pi by ring,
      hper.intervalIntegral_add_eq (-z.arg) 0, zero_add, hint_cos, hnorm, mul_comm]
  have hfun : (fun θ => triangleWidth p₁ p₂ p₃ θ) =
      fun θ => (1 / 2 : ℝ) *
        (|proj2 (p₁ - p₂) θ| + |proj2 (p₂ - p₃) θ| + |proj2 (p₃ - p₁) θ|) := by
    funext θ; unfold triangleWidth; rw [hrange]
    congr 2
    · congr 1 <;> (congr 1; simp [proj2]; ring)
    · congr 1; simp [proj2]; ring
  have hint : ∀ v : Fin 2 → ℝ, IntervalIntegrable (fun θ => |proj2 v θ|) volume 0 Real.pi :=
    fun v => (((continuous_const.mul Real.continuous_cos).add
      (continuous_const.mul Real.continuous_sin)).abs).intervalIntegrable _ _
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hint (p₁ - p₂)).add (hint (p₂ - p₃))) (hint (p₃ - p₁)),
    intervalIntegral.integral_add (hint (p₁ - p₂)) (hint (p₂ - p₃)),
    hint_vec, hint_vec, hint_vec]
  ring

end Consequence1_BipartiteCutRankIncompleteness

section Consequence2_EmergentMassCausalityAndDissipationFromNullRayCondensate

def spinorDyad (ξ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ξ (star ξ)

def fiveConsequencesSpinX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

def fiveConsequencesSpinZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

theorem fiveConsequences_matrix2_noncomm_witness :
    fiveConsequencesSpinX * fiveConsequencesSpinZ ≠
      fiveConsequencesSpinZ * fiveConsequencesSpinX := by
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hcomm
  simp only [fiveConsequencesSpinX, fiveConsequencesSpinZ, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

def spinorBracket (a b : Fin 2 → ℂ) : ℂ :=
  a 0 * b 1 - a 1 * b 0

def morrisonKaufman2 (R X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  R * (1 - R) * X + X * R * (1 - R)

theorem singleRay_null_and_zero_dissipation (ξ : Fin 2 → ℂ) (hξ : ξ ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    let D := spinorDyad ξ
    let Rhat := (D.trace)⁻¹ • D
    D.det = 0 ∧ Rhat * Rhat = Rhat ∧ morrisonKaufman2 Rhat X = 0 := by
  intro D Rhat
  have hdet : D.det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [D, spinorDyad, Matrix.vecMulVec_apply]
    ring
  have htr_re : (D.trace).re = Complex.normSq (ξ 0) + Complex.normSq (ξ 1) := by
    rw [Matrix.trace_fin_two]
    simp [D, spinorDyad, Matrix.vecMulVec_apply, Complex.mul_conj, Complex.add_re]
  have htr_ne : D.trace ≠ 0 := by
    intro h0
    have hre0 : Complex.normSq (ξ 0) + Complex.normSq (ξ 1) = 0 := by
      rw [← htr_re, h0, Complex.zero_re]
    apply hξ
    ext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · exact Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (ξ 1), hre0]) (Complex.normSq_nonneg _))
    · exact Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (ξ 0), hre0]) (Complex.normSq_nonneg _))
  have hD2 : D * D = D.trace • D := by
    ext i j
    rw [Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [D, spinorDyad, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two] <;> ring
  have hproj : Rhat * Rhat = Rhat := by
    dsimp [Rhat]
    rw [Matrix.smul_mul, Matrix.mul_smul, hD2, smul_smul, smul_smul,
      inv_mul_cancel_right₀ htr_ne]
  have hR1R : Rhat * (1 - Rhat) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hproj, sub_self]
  refine ⟨hdet, hproj, ?_⟩
  unfold morrisonKaufman2
  rw [hR1R, Matrix.zero_mul, zero_add, Matrix.mul_assoc X Rhat (1 - Rhat), hR1R, Matrix.mul_zero]

def rayCondensate {m : ℕ} (w : Fin m → ℝ) (ξ : Fin m → Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin m, (w a : ℂ) • spinorDyad (ξ a)

theorem rayCondensate_det_eq_wronskian_sum {m : ℕ} (w : Fin m → ℝ) (ξ : Fin m → Fin 2 → ℂ) :
    (rayCondensate w ξ).det =
      (((1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
        w a * w b * Complex.normSq (spinorBracket (ξ a) (ξ b)) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [rayCondensate, Matrix.sum_apply, Matrix.smul_apply, spinorDyad,
    Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  have hprod :
      (∑ a : Fin m, (w a : ℂ) * (ξ a 0 * star (ξ a 0))) *
          (∑ b : Fin m, (w b : ℂ) * (ξ b 1 * star (ξ b 1))) -
        (∑ a : Fin m, (w a : ℂ) * (ξ a 0 * star (ξ a 1))) *
          (∑ b : Fin m, (w b : ℂ) * (ξ b 1 * star (ξ b 0))) =
      ∑ a : Fin m, ∑ b : Fin m,
        ((w a * w b : ℝ) : ℂ) *
          (ξ a 0 * star (ξ a 0) * ξ b 1 * star (ξ b 1) -
            ξ a 0 * star (ξ a 1) * ξ b 1 * star (ξ b 0)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b a => (w a : ℂ) * (ξ a 0 * star (ξ a 0)) * ((w b : ℂ) * (ξ b 1 * star (ξ b 1))) -
        (w a : ℂ) * (ξ a 0 * star (ξ a 1)) * ((w b : ℂ) * (ξ b 1 * star (ξ b 0))))]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hprod]
  let F : Fin m → Fin m → ℂ := fun a b =>
    ((w a * w b : ℝ) : ℂ) *
      (ξ a 0 * star (ξ a 0) * ξ b 1 * star (ξ b 1) -
        ξ a 0 * star (ξ a 1) * ξ b 1 * star (ξ b 0))
  have hswap : (∑ a : Fin m, ∑ b : Fin m, F a b) = ∑ a : Fin m, ∑ b : Fin m, F b a :=
    Finset.sum_comm
  have hhalf : (∑ a : Fin m, ∑ b : Fin m, F a b) =
      (1 / 2 : ℂ) * ∑ a : Fin m, ∑ b : Fin m, (F a b + F b a) := by
    have hadd : (∑ a : Fin m, ∑ b : Fin m, (F a b + F b a)) =
        (∑ a : Fin m, ∑ b : Fin m, F a b) + (∑ a : Fin m, ∑ b : Fin m, F b a) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hadd, ← hswap]
    ring
  change (∑ a : Fin m, ∑ b : Fin m, F a b) = _
  rw [hhalf]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  dsimp [F]
  rw [← Complex.mul_conj (spinorBracket (ξ a) (ξ b))]
  simp only [spinorBracket, map_sub, map_mul, ← Complex.star_def]
  push_cast
  ring

private theorem mat2_mul_one_sub_of_trace_one (R : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : R.trace = 1) :
    R * (1 - R) = R.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.trace_fin_two] at htr
  have h1 : (1 : ℂ) = R 0 0 + R 1 1 := htr.symm
  ext i j
  rw [Matrix.det_fin_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · calc R 0 0 * (1 - R 0 0) - R 0 1 * R 1 0
        = R 0 0 * (R 0 0 + R 1 1 - R 0 0) - R 0 1 * R 1 0 := by rw [← htr]
      _ = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by ring
  · calc -(R 0 0 * R 0 1) + R 0 1 * (1 - R 1 1)
        = -(R 0 0 * R 0 1) + R 0 1 * ((R 0 0 + R 1 1) - R 1 1) := by rw [h1]
      _ = 0 := by ring
  · calc R 1 0 * (1 - R 0 0) - R 1 1 * R 1 0
        = R 1 0 * ((R 0 0 + R 1 1) - R 0 0) - R 1 1 * R 1 0 := by rw [h1]
      _ = 0 := by ring
  · calc -(R 1 0 * R 0 1) + R 1 1 * (1 - R 1 1)
        = -(R 1 0 * R 0 1) + R 1 1 * (R 0 0 + R 1 1 - R 1 1) := by rw [← htr]
      _ = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by ring

theorem multiRayCondensate_emergent_mass_interior_and_dissipation
    {m : ℕ} (w : Fin m → ℝ) (hw : ∀ a, 0 ≤ w a) (ξ : Fin m → Fin 2 → ℂ)
    (a₀ b₀ : Fin m) (hwa : 0 < w a₀) (hwb : 0 < w b₀)
    (hnoncol : spinorBracket (ξ a₀) (ξ b₀) ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    let C := rayCondensate w ξ
    let massSq := (1 / 2 : ℝ) * ∑ a : Fin m, ∑ b : Fin m,
      w a * w b * Complex.normSq (spinorBracket (ξ a) (ξ b))
    let trC := ∑ a : Fin m, w a * (Complex.normSq (ξ a 0) + Complex.normSq (ξ a 1))
    let Rhat := ((trC : ℂ))⁻¹ • C
    0 < massSq ∧
      0 < trC ∧
      C.det = (massSq : ℂ) ∧
      Rhat.PosDef ∧
      (1 - Rhat).PosDef ∧
      morrisonKaufman2 Rhat X = ((2 * massSq / trC ^ 2 : ℝ) : ℂ) • X ∧
      0 < 2 * massSq / trC ^ 2 := by
  intro C massSq trC Rhat
  have hterm_pos : 0 < w a₀ * w b₀ * Complex.normSq (spinorBracket (ξ a₀) (ξ b₀)) :=
    mul_pos (mul_pos hwa hwb) (Complex.normSq_pos.mpr hnoncol)
  have hmass_pos : 0 < massSq := by
    dsimp [massSq]
    have hle1 : w a₀ * w b₀ * Complex.normSq (spinorBracket (ξ a₀) (ξ b₀)) ≤
        ∑ b : Fin m, w a₀ * w b * Complex.normSq (spinorBracket (ξ a₀) (ξ b)) :=
      Finset.single_le_sum (f := fun b => w a₀ * w b * Complex.normSq (spinorBracket (ξ a₀) (ξ b)))
        (fun b _ => mul_nonneg (mul_nonneg (hw a₀) (hw b)) (Complex.normSq_nonneg _))
        (Finset.mem_univ b₀)
    have hle2 : ∑ b : Fin m, w a₀ * w b * Complex.normSq (spinorBracket (ξ a₀) (ξ b)) ≤
        ∑ a : Fin m, ∑ b : Fin m, w a * w b * Complex.normSq (spinorBracket (ξ a) (ξ b)) :=
      Finset.single_le_sum
        (f := fun a => ∑ b : Fin m, w a * w b * Complex.normSq (spinorBracket (ξ a) (ξ b)))
        (fun a _ => Finset.sum_nonneg fun b _ =>
          mul_nonneg (mul_nonneg (hw a) (hw b)) (Complex.normSq_nonneg _))
        (Finset.mem_univ a₀)
    exact mul_pos (by norm_num) (lt_of_lt_of_le hterm_pos (hle1.trans hle2))
  have hξa0 : ξ a₀ ≠ 0 := by
    intro h0
    apply hnoncol
    simp [spinorBracket, h0]
  have hnorm_a0 : 0 < Complex.normSq (ξ a₀ 0) + Complex.normSq (ξ a₀ 1) := by
    by_contra hle
    push Not at hle
    apply hξa0
    ext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · exact Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (ξ a₀ 1), hle]) (Complex.normSq_nonneg _))
    · exact Complex.normSq_eq_zero.mp
        (le_antisymm (by linarith [Complex.normSq_nonneg (ξ a₀ 0), hle]) (Complex.normSq_nonneg _))
  have htr_pos : 0 < trC := by
    dsimp [trC]
    have hle : w a₀ * (Complex.normSq (ξ a₀ 0) + Complex.normSq (ξ a₀ 1)) ≤
        ∑ a : Fin m, w a * (Complex.normSq (ξ a 0) + Complex.normSq (ξ a 1)) :=
      Finset.single_le_sum (fun a _ =>
        mul_nonneg (hw a) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)))
        (Finset.mem_univ a₀)
    exact lt_of_lt_of_le (mul_pos hwa hnorm_a0) hle
  have hC_det : C.det = (massSq : ℂ) := rayCondensate_det_eq_wronskian_sum w ξ
  have hC_tr : C.trace = (trC : ℂ) := by
    dsimp [C, rayCondensate, trC]
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, Matrix.trace_fin_two, spinorDyad, Matrix.vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [Complex.mul_conj]; ring
  have htrC_ne : (trC : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htr_pos.ne'
  have hRhat_tr : Rhat.trace = 1 := by
    dsimp [Rhat]
    rw [Matrix.trace_smul, hC_tr, smul_eq_mul, inv_mul_cancel₀ htrC_ne]
  have hRhat_det : Rhat.det = ((massSq / trC ^ 2 : ℝ) : ℂ) := by
    dsimp [Rhat]
    rw [Matrix.det_smul, Fintype.card_fin, hC_det]
    push_cast
    field_simp [htrC_ne]
  have hR1R : Rhat * (1 - Rhat) = ((massSq / trC ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [mat2_mul_one_sub_of_trace_one Rhat hRhat_tr, hRhat_det]
  have hMK : morrisonKaufman2 Rhat X = ((2 * massSq / trC ^ 2 : ℝ) : ℂ) • X := by
    unfold morrisonKaufman2
    rw [hR1R, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc X Rhat (1 - Rhat),
      hR1R, Matrix.mul_smul, Matrix.mul_one, ← add_smul]
    congr 1
    push_cast
    ring
  have hC_herm : C.IsHermitian := by
    change Cᴴ = C
    dsimp [C, rayCondensate]
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext i j
    simp [spinorDyad, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm,
      mul_left_comm, mul_assoc]
  have hRhat_herm : Rhat.IsHermitian := by
    change Rhatᴴ = Rhat
    have hreal : Rhat = (trC⁻¹ : ℝ) • C := by
      ext i j; simp [Rhat, Complex.real_smul]
    rw [hreal, smul_real_conjTranspose, hC_herm.eq]
  have hC_pos : C.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hC_herm, fun v hv => RCLike.pos_iff.mpr ⟨?_, herm_dotProduct_im_zero hC_herm v⟩⟩
    have hquad : ∀ u : Fin 2 → ℂ,
        (star v ⬝ᵥ (spinorDyad u *ᵥ v)).re = Complex.normSq (star v ⬝ᵥ u) := by
      intro u
      have hval : star v ⬝ᵥ (spinorDyad u *ᵥ v) = (star v ⬝ᵥ u) * star (star v ⬝ᵥ u) := by
        simp only [spinorDyad, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hval, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hsum : (star v ⬝ᵥ (C *ᵥ v)).re =
        ∑ a : Fin m, w a * Complex.normSq (star v ⬝ᵥ ξ a) := by
      have hmv : (rayCondensate w ξ) *ᵥ v =
          ∑ a : Fin m, (w a : ℂ) • (spinorDyad (ξ a) *ᵥ v) := by
        ext i
        simp [rayCondensate, Matrix.mulVec, dotProduct, Matrix.sum_apply, Fin.sum_univ_two,
          Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      dsimp [C]
      rw [hmv, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hquad]
    rw [RCLike.re_to_complex, hsum]
    have hboth : ¬ (star v ⬝ᵥ ξ a₀ = 0 ∧ star v ⬝ᵥ ξ b₀ = 0) := by
      rintro ⟨h1, h2⟩
      apply hv
      have hcomb : ∀ i : Fin 2, star (v i) * spinorBracket (ξ a₀) (ξ b₀) = 0 := by
        intro i
        fin_cases i
        · calc star (v 0) * (ξ a₀ 0 * ξ b₀ 1 - ξ a₀ 1 * ξ b₀ 0)
              = (star (v 0) * ξ a₀ 0 + star (v 1) * ξ a₀ 1) * ξ b₀ 1 -
                  (star (v 0) * ξ b₀ 0 + star (v 1) * ξ b₀ 1) * ξ a₀ 1 := by ring
            _ = (star v ⬝ᵥ ξ a₀) * ξ b₀ 1 - (star v ⬝ᵥ ξ b₀) * ξ a₀ 1 := by
                  simp [dotProduct, Fin.sum_univ_two]
            _ = 0 := by rw [h1, h2]; simp
        · calc star (v 1) * (ξ a₀ 0 * ξ b₀ 1 - ξ a₀ 1 * ξ b₀ 0)
              = (star (v 0) * ξ b₀ 0 + star (v 1) * ξ b₀ 1) * ξ a₀ 0 -
                  (star (v 0) * ξ a₀ 0 + star (v 1) * ξ a₀ 1) * ξ b₀ 0 := by ring
            _ = (star v ⬝ᵥ ξ b₀) * ξ a₀ 0 - (star v ⬝ᵥ ξ a₀) * ξ b₀ 0 := by
                  simp [dotProduct, Fin.sum_univ_two]
            _ = 0 := by rw [h1, h2]; simp
      ext i
      have h0 := (mul_eq_zero.mp (hcomb i)).resolve_right hnoncol
      exact star_eq_zero.mp h0
    rcases not_and_or.mp hboth with ha | hb
    · have hle : w a₀ * Complex.normSq (star v ⬝ᵥ ξ a₀) ≤
          ∑ a : Fin m, w a * Complex.normSq (star v ⬝ᵥ ξ a) :=
        Finset.single_le_sum (f := fun a => w a * Complex.normSq (star v ⬝ᵥ ξ a))
          (fun a _ => mul_nonneg (hw a) (Complex.normSq_nonneg (star v ⬝ᵥ ξ a))) (Finset.mem_univ a₀)
      exact lt_of_lt_of_le (mul_pos hwa (Complex.normSq_pos.mpr ha)) hle
    · have hle : w b₀ * Complex.normSq (star v ⬝ᵥ ξ b₀) ≤
          ∑ a : Fin m, w a * Complex.normSq (star v ⬝ᵥ ξ a) :=
        Finset.single_le_sum (f := fun a => w a * Complex.normSq (star v ⬝ᵥ ξ a))
          (fun a _ => mul_nonneg (hw a) (Complex.normSq_nonneg (star v ⬝ᵥ ξ a))) (Finset.mem_univ b₀)
      exact lt_of_lt_of_le (mul_pos hwb (Complex.normSq_pos.mpr hb)) hle
  have hRhat_pos : Rhat.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hRhat_herm, fun v hv => RCLike.pos_iff.mpr ⟨?_, herm_dotProduct_im_zero hRhat_herm v⟩⟩
    have h1 : Rhat *ᵥ v = ((trC : ℂ))⁻¹ • (C *ᵥ v) := Matrix.smul_mulVec _ _ _
    rw [h1, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_inv, RCLike.re_to_complex,
      Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr htr_pos) (hC_pos.re_dotProduct_pos hv)
  have h1R_pos : (1 - Rhat).PosDef := by
    have h1RH : (1 - Rhat).IsHermitian := Matrix.isHermitian_one.sub hRhat_herm
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨h1RH, fun v hv => RCLike.pos_iff.mpr ⟨?_, herm_dotProduct_im_zero h1RH v⟩⟩
    let wv : Fin 2 → ℂ := (1 - Rhat) *ᵥ v
    have hR1R_comm : (1 - Rhat) * Rhat = Rhat * (1 - Rhat) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have hwv_ne : wv ≠ 0 := by
      intro h0
      have hmul : Rhat *ᵥ wv = 0 := by rw [h0, Matrix.mulVec_zero]
      dsimp [wv] at hmul
      rw [Matrix.mulVec_mulVec, hR1R, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
      have hsc_ne : ((massSq / trC ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos hmass_pos (sq_pos_of_pos htr_pos)).ne'
      exact hv ((smul_eq_zero.mp hmul).resolve_left hsc_ne)
    have hRhat_wv : 0 < RCLike.re (star wv ⬝ᵥ (Rhat *ᵥ wv)) := hRhat_pos.re_dotProduct_pos hwv_ne
    have hid_wv : star wv ⬝ᵥ (Rhat *ᵥ wv) =
        ((massSq / trC ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ ((1 - Rhat) *ᵥ v)) := by
      dsimp [wv]
      have h1 : Rhat *ᵥ ((1 - Rhat) *ᵥ v) = ((massSq / trC ^ 2 : ℝ) : ℂ) • v := by
        rw [Matrix.mulVec_mulVec, hR1R, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hconj : star ((1 - Rhat) *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ ((1 - Rhat) *ᵥ v) := by
        have hH : (1 - Rhat)ᴴ = 1 - Rhat := h1RH.eq
        calc star ((1 - Rhat) *ᵥ v) ⬝ᵥ v
            = ∑ i : Fin 2, (∑ j : Fin 2, star ((1 - Rhat) i j) * star (v j)) * v i := by
                simp [dotProduct, Matrix.mulVec, star_sum, star_mul']
          _ = ∑ j : Fin 2, star (v j) * ∑ i : Fin 2, (1 - Rhat)ᴴ j i * v i := by
                simp only [Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = star v ⬝ᵥ ((1 - Rhat) *ᵥ v) := by rw [hH]; rfl
      rw [h1, dotProduct_smul, smul_eq_mul, hconj]
    rw [hid_wv, RCLike.re_to_complex, Complex.re_ofReal_mul, ← RCLike.re_to_complex] at hRhat_wv
    exact (mul_pos_iff_of_pos_left (div_pos hmass_pos (sq_pos_of_pos htr_pos))).mp hRhat_wv
  exact ⟨hmass_pos, htr_pos, hC_det, hRhat_pos, h1R_pos, hMK,
    div_pos (by linarith) (sq_pos_of_pos htr_pos)⟩

end Consequence2_EmergentMassCausalityAndDissipationFromNullRayCondensate

section Consequence3_SupergrassmannianBerezinianLevelRankAndPfaffian

@[ext]
structure Grassmann2 where
  body : ℂ
  θ₁ : ℂ
  θ₂ : ℂ
  θ₁₂ : ℂ

def Grassmann2.one : Grassmann2 :=
  ⟨1, 0, 0, 0⟩

def Grassmann2.sub (x y : Grassmann2) : Grassmann2 :=
  ⟨x.body - y.body, x.θ₁ - y.θ₁, x.θ₂ - y.θ₂, x.θ₁₂ - y.θ₁₂⟩

def Grassmann2.mul (x y : Grassmann2) : Grassmann2 :=
  ⟨x.body * y.body,
   x.body * y.θ₁ + x.θ₁ * y.body,
   x.body * y.θ₂ + x.θ₂ * y.body,
   x.body * y.θ₁₂ + x.θ₁₂ * y.body + x.θ₁ * y.θ₂ - x.θ₂ * y.θ₁⟩

def Grassmann2.inv (x : Grassmann2) : Grassmann2 :=
  ⟨x.body⁻¹, -x.θ₁ / x.body ^ 2, -x.θ₂ / x.body ^ 2, -x.θ₁₂ / x.body ^ 2⟩

theorem Grassmann2.mul_inv (x : Grassmann2) (hx : x.body ≠ 0) :
    x.mul x.inv = Grassmann2.one := by
  ext <;> dsimp [Grassmann2.mul, Grassmann2.inv, Grassmann2.one] <;>
    field_simp [hx] <;> ring

def berezinian11 (a β γ d : Grassmann2) : Grassmann2 :=
  (a.sub ((β.mul d.inv).mul γ)).mul d.inv

theorem berezinian11_body_soul_split (a₀ b c d₀ : ℂ) :
    let a : Grassmann2 := ⟨a₀, 0, 0, 0⟩
    let β : Grassmann2 := ⟨0, b, 0, 0⟩
    let γ : Grassmann2 := ⟨0, 0, c, 0⟩
    let d : Grassmann2 := ⟨d₀, 0, 0, 0⟩
    ∀ (hd : d₀ ≠ 0),
      berezinian11 a β γ d = ⟨a₀ / d₀, 0, 0, -(b * c) / d₀ ^ 2⟩ := by
  intro a β γ d hd
  ext <;> dsimp [berezinian11, Grassmann2.sub, Grassmann2.mul, Grassmann2.inv, a, β, γ, d] <;>
    field_simp [hd] <;> ring

theorem berezinian11_parity_swap_inv (a₀ b c d₀ : ℂ) (ha : a₀ ≠ 0) (hd : d₀ ≠ 0) :
    let a : Grassmann2 := ⟨a₀, 0, 0, 0⟩
    let β : Grassmann2 := ⟨0, b, 0, 0⟩
    let γ : Grassmann2 := ⟨0, 0, c, 0⟩
    let d : Grassmann2 := ⟨d₀, 0, 0, 0⟩
    (berezinian11 a β γ d).mul (berezinian11 d γ β a) = Grassmann2.one := by
  intro a β γ d
  ext <;>
    dsimp [berezinian11, Grassmann2.sub, Grassmann2.mul, Grassmann2.inv, Grassmann2.one,
      a, β, γ, d] <;>
    field_simp [ha, hd] <;> ring

def sugawaraCentralChargeSUN (N k : ℝ) : ℝ :=
  k * (N ^ 2 - 1) / (N + k)

def sugawaraCentralChargeUN (N k : ℝ) : ℝ :=
  sugawaraCentralChargeSUN N k + 1

theorem sugawara_level_rank_duality (Nc Nf : ℝ) (hsum : Nc + Nf ≠ 0) :
    sugawaraCentralChargeSUN Nc Nf + sugawaraCentralChargeUN Nf Nc = Nc * Nf := by
  unfold sugawaraCentralChargeUN sugawaraCentralChargeSUN
  have hsum' : Nf + Nc ≠ 0 := by rwa [add_comm]
  field_simp [hsum, hsum']
  ring

def skew4 (p01 p02 p03 p12 p13 p23 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, p01, p02, p03;
     -p01, 0, p12, p13;
     -p02, -p12, 0, p23;
     -p03, -p13, -p23, 0]

def pfaffian4 (p01 p02 p03 p12 p13 p23 : ℂ) : ℂ :=
  p01 * p23 - p02 * p13 + p03 * p12

theorem pfaffian4_sq_eq_det (p01 p02 p03 p12 p13 p23 : ℂ) :
    (pfaffian4 p01 p02 p03 p12 p13 p23) ^ 2 = (skew4 p01 p02 p03 p12 p13 p23).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.castSucc_lt_castSucc_iff, skew4, pfaffian4]
  norm_num
  ring

def chiralBagInteriorCharge (θ : ℝ) : ℝ :=
  1 - (θ - Real.sin θ * Real.cos θ) / Real.pi

def chiralBagExteriorCharge (θ : ℝ) : ℝ :=
  (θ - Real.sin θ * Real.cos θ) / Real.pi

theorem cheshireCat_baryon_number_invariant (θ : ℝ → ℝ) (R : ℝ) :
    chiralBagInteriorCharge (θ R) + chiralBagExteriorCharge (θ R) = 1 := by
  unfold chiralBagInteriorCharge chiralBagExteriorCharge
  ring

end Consequence3_SupergrassmannianBerezinianLevelRankAndPfaffian

section Consequence4_SingularityFreeChartSwitching

def IsDrazinInverse {A : Type*} [Monoid A] (M D : A) (k : ℕ) : Prop :=
  M * D = D * M ∧ D * M * D = D ∧ M ^ (k + 1) * D = M ^ k

theorem drazin_core_commutes_with_flow {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M D : A} {k : ℕ} (h : IsDrazinInverse M D k) (t : ℝ) :
    let Pcore := M * D
    M * Pcore = Pcore * M ∧
      NormedSpace.exp (t • M) * Pcore = Pcore * NormedSpace.exp (t • M) := by
  intro Pcore
  have hcomm : Commute M Pcore := by
    calc M * (M * D) = M * (D * M) := by rw [h.1]
      _ = (M * D) * M := (mul_assoc _ _ _).symm
  refine ⟨hcomm.eq, ?_⟩
  have hcomm_t : Commute (t • M) Pcore := hcomm.smul_left t
  have hsum : Summable (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹) • (t • M) ^ n) :=
    (NormedSpace.norm_expSeries_summable_of_mem_ball' (𝕂 := ℝ) (t • M)
      ((NormedSpace.expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)).of_norm
  rw [NormedSpace.exp_eq_tsum ℝ, ← hsum.tsum_mul_right Pcore, ← hsum.tsum_mul_left Pcore]
  refine tsum_congr fun n => ?_
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, (hcomm_t.pow_left n).eq]

theorem dikin_damped_step_preserves_pauli_interior {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (Δ : ℝ) :
    let g := (r⁻¹ ^ 2 + (1 - r)⁻¹ ^ 2) * Δ ^ 2
    let rNext := r + Δ / (1 + Real.sqrt g)
    0 < rNext ∧ rNext < 1 := by
  intro g rNext
  have hr1_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hden : 0 < 1 + Real.sqrt g := by linarith [Real.sqrt_nonneg g]
  have h_r : (Δ / r) ^ 2 ≤ g := by
    dsimp [g]
    rw [div_pow, inv_pow, inv_pow]
    have hnn : 0 ≤ ((1 - r) ^ 2)⁻¹ * Δ ^ 2 := by positivity
    have h1 : Δ ^ 2 / r ^ 2 = (r ^ 2)⁻¹ * Δ ^ 2 := by ring
    rw [h1, add_mul]
    exact le_add_of_nonneg_right hnn
  have h_1r : (Δ / (1 - r)) ^ 2 ≤ g := by
    dsimp [g]
    rw [div_pow, inv_pow, inv_pow]
    have hnn : 0 ≤ (r ^ 2)⁻¹ * Δ ^ 2 := by positivity
    have h1 : Δ ^ 2 / (1 - r) ^ 2 = ((1 - r) ^ 2)⁻¹ * Δ ^ 2 := by ring
    rw [h1, add_mul]
    exact le_add_of_nonneg_left hnn
  have habs_r : |Δ / (1 + Real.sqrt g)| < r := by
    rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    have hsq : |Δ| / r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hr0.le), div_pow, sq_abs]
      exact Real.sqrt_le_sqrt (by rwa [div_pow] at h_r)
    have hlt : |Δ| / r < 1 + Real.sqrt g := by linarith
    calc |Δ| = (|Δ| / r) * r := (div_mul_cancel₀ _ hr0.ne').symm
      _ < (1 + Real.sqrt g) * r := mul_lt_mul_of_pos_right hlt hr0
      _ = r * (1 + Real.sqrt g) := mul_comm _ _
  have habs_1r : |Δ / (1 + Real.sqrt g)| < 1 - r := by
    rw [abs_div, abs_of_pos hden, div_lt_iff₀ hden]
    have hsq : |Δ| / (1 - r) ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (div_nonneg (abs_nonneg _) hr1_pos.le), div_pow, sq_abs]
      exact Real.sqrt_le_sqrt (by rwa [div_pow] at h_1r)
    have hlt : |Δ| / (1 - r) < 1 + Real.sqrt g := by linarith
    calc |Δ| = (|Δ| / (1 - r)) * (1 - r) := (div_mul_cancel₀ _ hr1_pos.ne').symm
      _ < (1 + Real.sqrt g) * (1 - r) := mul_lt_mul_of_pos_right hlt hr1_pos
      _ = (1 - r) * (1 + Real.sqrt g) := mul_comm _ _
  dsimp [rNext]
  exact ⟨by linarith [(abs_lt.mp habs_r).1], by linarith [(abs_lt.mp habs_1r).2]⟩

def kreinAdjoint {n : ℕ} (K X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  K * Xᴴ * K

theorem krein_cayley_preserves_pure_projector {n : ℕ}
    (K R Ω : Matrix (Fin n) (Fin n) ℂ) (τ : ℝ)
    (hK2 : K * K = 1) (hΩ : Ωᴴ = -Ω) (hkrein : kreinAdjoint K Ω = -Ω)
    (hpure : R * R = R) :
    let C := (1 - τ • Ω) * (1 + τ • Ω)⁻¹
    let Rnext := C * R * kreinAdjoint K C
    (1 + τ • Ω).det ≠ 0 ∧ kreinAdjoint K C * C = 1 ∧ Rnext * Rnext = Rnext := by
  intro C Rnext
  have hdet : (1 + τ • Ω).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := 1 + τ • Ω)).mpr h0
    have hre0 : (star v ⬝ᵥ ((1 + τ • Ω) *ᵥ v)).re = 0 := by
      rw [hv, dotProduct_zero, Complex.zero_re]
    have hskew_re : (star v ⬝ᵥ (Ω *ᵥ v)).re = 0 := by
      have hconj : star (star v ⬝ᵥ (Ω *ᵥ v)) = -(star v ⬝ᵥ (Ω *ᵥ v)) := by
        calc star (star v ⬝ᵥ (Ω *ᵥ v))
            = star v ⬝ᵥ (Ωᴴ *ᵥ v) := by
                simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
                  Matrix.conjTranspose_apply, star_star, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = -(star v ⬝ᵥ (Ω *ᵥ v)) := by rw [hΩ, Matrix.neg_mulVec, dotProduct_neg]
      have hr := congrArg Complex.re hconj
      rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at hr
      have h2 : (2 : ℝ) * (star v ⬝ᵥ (Ω *ᵥ v)).re = 0 := by
        rw [two_mul]
        exact add_eq_zero_iff_eq_neg.mpr hr
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, Complex.add_re, Complex.smul_re, hskew_re, smul_zero, add_zero] at hre0
    have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin n, Complex.normSq (v i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at hre0
    apply hv0
    ext i
    exact Complex.normSq_eq_zero.mp (hre0 i (Finset.mem_univ i))
  let W := (1 + τ • Ω)⁻¹
  have hunit_det : IsUnit (1 + τ • Ω).det := isUnit_iff_ne_zero.mpr hdet
  have hWL : W * (1 + τ • Ω) = 1 := Matrix.nonsing_inv_mul _ hunit_det
  have hWR : (1 + τ • Ω) * W = 1 := Matrix.mul_nonsing_inv _ hunit_det
  have hK_alg : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      kreinAdjoint K (X * Y) = kreinAdjoint K Y * kreinAdjoint K X := fun X Y => by
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_mul]
    calc K * (Yᴴ * Xᴴ) * K = K * Yᴴ * (K * K) * Xᴴ * K := by
          rw [hK2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (K * Yᴴ * K) * (K * Xᴴ * K) := by simp only [Matrix.mul_assoc]
  have hK1 : kreinAdjoint K (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    unfold kreinAdjoint; rw [Matrix.conjTranspose_one, Matrix.mul_one, hK2]
  have hK_sub : kreinAdjoint K (1 - τ • Ω) = 1 + τ • Ω := by
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_sub, smul_real_conjTranspose, Matrix.conjTranspose_one,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hK2, Matrix.mul_smul, Matrix.smul_mul]
    change 1 - τ • kreinAdjoint K Ω = 1 + τ • Ω
    rw [hkrein, smul_neg, sub_neg_eq_add]
  have hK_add : kreinAdjoint K (1 + τ • Ω) = 1 - τ • Ω := by
    unfold kreinAdjoint
    rw [Matrix.conjTranspose_add, smul_real_conjTranspose, Matrix.conjTranspose_one,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hK2, Matrix.mul_smul, Matrix.smul_mul]
    change 1 + τ • kreinAdjoint K Ω = 1 - τ • Ω
    rw [hkrein, smul_neg, ← sub_eq_add_neg]
  have hKW_L : kreinAdjoint K W * (1 - τ • Ω) = 1 := by
    calc kreinAdjoint K W * (1 - τ • Ω)
        = kreinAdjoint K W * kreinAdjoint K (1 + τ • Ω) := by rw [hK_add]
      _ = kreinAdjoint K ((1 + τ • Ω) * W) := (hK_alg _ _).symm
      _ = 1 := by rw [hWR, hK1]
  have hcomm_pm : (1 + τ • Ω) * (1 - τ • Ω) = (1 - τ • Ω) * (1 + τ • Ω) := by
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub]
    abel
  have hCL : kreinAdjoint K C * C = 1 := by
    have hKC : kreinAdjoint K C = kreinAdjoint K W * (1 + τ • Ω) := by
      dsimp [C]; rw [hK_alg, hK_sub]
    calc kreinAdjoint K C * C
        = (kreinAdjoint K W * (1 + τ • Ω)) * ((1 - τ • Ω) * W) := by rw [hKC]
      _ = kreinAdjoint K W * ((1 + τ • Ω) * (1 - τ • Ω)) * W := by simp only [Matrix.mul_assoc]
      _ = (kreinAdjoint K W * (1 - τ • Ω)) * ((1 + τ • Ω) * W) := by
            rw [hcomm_pm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hKW_L, hWR, Matrix.mul_one]
  refine ⟨hdet, hCL, ?_⟩
  dsimp [Rnext]
  calc (C * R * kreinAdjoint K C) * (C * R * kreinAdjoint K C)
      = C * R * (kreinAdjoint K C * C) * R * kreinAdjoint K C := by simp only [Matrix.mul_assoc]
    _ = C * (R * R) * kreinAdjoint K C := by rw [hCL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = C * R * kreinAdjoint K C := by rw [hpure]

end Consequence4_SingularityFreeChartSwitching

section Consequence5_ProjectiveCocycleKernelAndOpenFrontierSockets

theorem projective_lift_satisfies_twoCocycle
    {G : Type*} [Group G] {A : Type*} [Ring A] [Algebra ℂ A]
    (ρ : G → A) (hρ_ne : ∀ g : G, ρ g ≠ 0)
    (ω : G → G → ℂ)
    (hlift : ∀ g₁ g₂ : G, ρ g₁ * ρ g₂ = ω g₁ g₂ • ρ (g₁ * g₂))
    (g₁ g₂ g₃ : G) :
    ω g₁ g₂ * ω (g₁ * g₂) g₃ = ω g₂ g₃ * ω g₁ (g₂ * g₃) := by
  have hL : (ρ g₁ * ρ g₂) * ρ g₃ = (ω g₁ g₂ * ω (g₁ * g₂) g₃) • ρ (g₁ * g₂ * g₃) := by
    rw [hlift g₁ g₂, Algebra.smul_mul_assoc, hlift (g₁ * g₂) g₃, smul_smul]
  have hR : ρ g₁ * (ρ g₂ * ρ g₃) = (ω g₂ g₃ * ω g₁ (g₂ * g₃)) • ρ (g₁ * g₂ * g₃) := by
    rw [hlift g₂ g₃, Algebra.mul_smul_comm, hlift g₁ (g₂ * g₃), smul_smul, mul_assoc g₁ g₂ g₃]
  have heq : (ω g₁ g₂ * ω (g₁ * g₂) g₃) • ρ (g₁ * g₂ * g₃) =
      (ω g₂ g₃ * ω g₁ (g₂ * g₃)) • ρ (g₁ * g₂ * g₃) := by
    rw [← hL, ← hR, mul_assoc]
  have hsub : (ω g₁ g₂ * ω (g₁ * g₂) g₃ - ω g₂ g₃ * ω g₁ (g₂ * g₃)) • ρ (g₁ * g₂ * g₃) = 0 := by
    rw [sub_smul, heq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (hρ_ne (g₁ * g₂ * g₃)))

structure ChiralLiouvilleGoldstoneSocket where
  mFloor : ℝ
  hmFloor : 0 < mFloor
  fPi : ℝ
  hfPi : 0 < fPi
  qbarq : ℝ
  hqbarq : qbarq < 0
  δGoldstone : ℝ → ℝ
  mHadronSq : ℝ → ℝ
  eff_mass_eq : ∀ mq : ℝ, mHadronSq mq = mFloor ^ 2 - (mq * qbarq) / fPi ^ 2 - δGoldstone mq

/-- Constructive non-degeneracy witness for `ChiralLiouvilleGoldstoneSocket`. -/
def chiralLiouvilleGoldstoneSocket_witness : ChiralLiouvilleGoldstoneSocket where
  mFloor := 1
  hmFloor := by norm_num
  fPi := 1
  hfPi := by norm_num
  qbarq := -1
  hqbarq := by norm_num
  δGoldstone := fun _ => 1
  mHadronSq := fun mq => 1 ^ 2 - (mq * (-1)) / 1 ^ 2 - 1
  eff_mass_eq := fun _ => rfl

theorem chiralLiouville_massless_pion_requires_goldstone_compensation
    (S : ChiralLiouvilleGoldstoneSocket) :
    S.mHadronSq 0 = 0 ↔ S.δGoldstone 0 = S.mFloor ^ 2 := by
  rw [S.eff_mass_eq 0, zero_mul, zero_div, sub_zero, sub_eq_zero, eq_comm]

structure AmbidextrousGooglySocket (n : ℕ) where
  leftSector : Fin n → ℂ
  rightSector : Fin n → ℂ
  noncommCommutator : ℝ → Matrix (Fin n) (Fin n) ℂ
  classical_limit : noncommCommutator 0 = 0
  palatial_quantization : ∀ ħ : ℝ, noncommCommutator ħ = (ħ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Constructive non-degeneracy witness for `AmbidextrousGooglySocket`. -/
def ambidextrousGooglySocket_witness (n : ℕ) : AmbidextrousGooglySocket n where
  leftSector := 0
  rightSector := 0
  noncommCommutator := fun ħ => (ħ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  classical_limit := by simp
  palatial_quantization := fun _ => rfl

theorem ambidextrousGoogly_palatial_canonical (S : AmbidextrousGooglySocket 4)
    {ħ : ℝ} (hħ : ħ ≠ 0) :
    (S.noncommCommutator ħ).det = ((ħ ^ 4 : ℝ) : ℂ) ∧ (S.noncommCommutator ħ).det ≠ 0 := by
  rw [S.palatial_quantization, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  push_cast
  exact ⟨rfl, pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hħ)⟩

structure ContinuumLeeYangXiSocket where
  Zlim : ℂ → ℂ
  xiCompleted : ℂ → ℂ
  exterior_zeroFree : ∀ z : ℂ, 1 < ‖z‖ → Zlim z ≠ 0
  interior_zeroFree : ∀ z : ℂ, ‖z‖ < 1 → Zlim z ≠ 0
  xi_zero_iff_cayley : ∀ s : ℂ, 1 - s ≠ 0 → (xiCompleted s = 0 ↔ Zlim (s / (1 - s)) = 0)
  xi_at_one_ne_zero : xiCompleted 1 ≠ 0

/-- Constructive non-degeneracy witness for `ContinuumLeeYangXiSocket` (critical-line zero at `1/2`). -/
def continuumLeeYangXiSocket_witness : ContinuumLeeYangXiSocket where
  Zlim := fun z => z - 1
  xiCompleted := fun s => 2 * s - 1
  exterior_zeroFree := fun z hz h0 => by
    have : z = 1 := sub_eq_zero.mp h0
    rw [this, norm_one] at hz
    exact lt_irrefl 1 hz
  interior_zeroFree := fun z hz h0 => by
    have : z = 1 := sub_eq_zero.mp h0
    rw [this, norm_one] at hz
    exact lt_irrefl 1 hz
  xi_zero_iff_cayley := fun s hs => by
    have h1 : s / (1 - s) - 1 = (2 * s - 1) / (1 - s) := by
      field_simp [hs]
      ring
    rw [h1, div_eq_zero_iff]
    simp [hs]
  xi_at_one_ne_zero := by norm_num

theorem continuumLeeYangXiSocket_implies_critical_line
    (S : ContinuumLeeYangXiSocket) (s : ℂ) (hxi : S.xiCompleted s = 0) :
    s.re = 1 / 2 := by
  have hs1 : 1 - s ≠ 0 := by
    intro h0
    have hs_eq : s = 1 := (sub_eq_zero.mp h0).symm
    exact S.xi_at_one_ne_zero (hs_eq ▸ hxi)
  have hZ : S.Zlim (s / (1 - s)) = 0 := (S.xi_zero_iff_cayley s hs1).mp hxi
  have hnorm1 : ‖s / (1 - s)‖ = 1 := by
    apply le_antisymm
    · by_contra hgt; push Not at hgt; exact S.exterior_zeroFree _ hgt hZ
    · by_contra hlt; push Not at hlt; exact S.interior_zeroFree _ hlt hZ
  have hden : 0 < ‖1 - s‖ := norm_pos_iff.mpr hs1
  rw [norm_div, div_eq_one_iff_eq hden.ne'] at hnorm1
  have hsq : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by rw [hnorm1]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq
  linarith

end Consequence5_ProjectiveCocycleKernelAndOpenFrontierSockets

end InfoGeometry.Physics.FiveConsequencesSynthesis
