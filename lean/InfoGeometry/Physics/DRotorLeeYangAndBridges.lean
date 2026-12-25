/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace DRotorLeeYangAndBridges

open Matrix MeasureTheory

section ForwardTubeAndLieBall

def bilDot {m : ℕ} (a b : Fin m → ℂ) : ℂ :=
  ∑ j : Fin m, a j * b j

def realNormSq {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, v j ^ 2

def complexNormSq {m : ℕ} (q : Fin m → ℂ) : ℝ :=
  ∑ j : Fin m, Complex.normSq (q j)

def InForwardTube {d : ℕ} (h : ℂ × (Fin d → ℂ)) : Prop :=
  Real.sqrt (realNormSq fun j => (h.2 j).im) < h.1.re

def InK {d : ℕ} (g : ℂ × (Fin d → ℂ)) : Prop :=
  ∃ v : Fin d → ℝ, realNormSq v ≤ 1 ∧ g.1 = 1 ∧ ∀ j, g.2 j = Complex.I * (v j : ℂ)

def pairDot {d : ℕ} (a b : ℂ × (Fin d → ℂ)) : ℂ :=
  a.1 * b.1 + bilDot a.2 b.2

def OnComplexSphere {d : ℕ} (s : ℂ × (Fin d → ℂ)) : Prop :=
  pairDot s s = 1

def InD {d : ℕ} (s : ℂ × (Fin d → ℂ)) : Prop :=
  OnComplexSphere s ∧ InForwardTube s

private theorem real_cauchy_schwarz {m : ℕ} (u v : Fin m → ℝ) :
    (∑ j : Fin m, u j * v j) ^ 2 ≤ realNormSq u * realNormSq v := by
  by_cases hu : realNormSq u = 0
  · have hu0 : ∀ j, u j = 0 := fun j => by
      have hle : u j ^ 2 ≤ realNormSq u :=
        Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (le_antisymm (hu ▸ hle) (sq_nonneg _))
    simp [hu0, hu]
  · have hupos : 0 < realNormSq u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg (u j)) (Ne.symm hu)
    let t : ℝ := (∑ j : Fin m, u j * v j) / realNormSq u
    have hnn : 0 ≤ ∑ j : Fin m, (v j - t * u j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : (∑ j : Fin m, (v j - t * u j) ^ 2) =
        realNormSq v - 2 * t * (∑ j : Fin m, u j * v j) + t ^ 2 * realNormSq u := by
      have hterm : ∀ j : Fin m, (v j - t * u j) ^ 2 =
          v j ^ 2 - 2 * t * (u j * v j) + t ^ 2 * u j ^ 2 := fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [hexp] at hnn
    have hclear : 0 ≤ (realNormSq u * realNormSq v - (∑ j : Fin m, u j * v j) ^ 2) / realNormSq u := by
      have heq : (realNormSq u * realNormSq v - (∑ j : Fin m, u j * v j) ^ 2) / realNormSq u =
          realNormSq v - 2 * t * (∑ j : Fin m, u j * v j) + t ^ 2 * realNormSq u := by
        dsimp [t]; field_simp [hupos.ne']; ring
      rw [heq]; exact hnn
    have hmul := mul_nonneg hclear hupos.le
    rw [div_mul_cancel₀ _ hupos.ne'] at hmul
    linarith

theorem forwardTube_iff_sq {d : ℕ} (h : ℂ × (Fin d → ℂ)) :
    InForwardTube h ↔ 0 < h.1.re ∧ realNormSq (fun j => (h.2 j).im) < h.1.re ^ 2 := by
  unfold InForwardTube
  constructor
  · intro hlt
    have hpos : 0 < h.1.re := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
    refine ⟨hpos, ?_⟩
    have hsq : Real.sqrt (realNormSq fun j => (h.2 j).im) ^ 2 < h.1.re ^ 2 := by
      nlinarith [Real.sqrt_nonneg (realNormSq fun j => (h.2 j).im)]
    have hnn : 0 ≤ realNormSq fun j => (h.2 j).im :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    rwa [Real.sq_sqrt hnn] at hsq
  · rintro ⟨hpos, hsq⟩
    rw [← Real.sqrt_sq hpos.le]
    exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _) hsq

theorem forwardTube_add {d : ℕ} {h₁ h₂ : ℂ × (Fin d → ℂ)}
    (h1 : InForwardTube h₁) (h2 : InForwardTube h₂) :
    InForwardTube (h₁.1 + h₂.1, h₁.2 + h₂.2) := by
  have h1s := (forwardTube_iff_sq h₁).mp h1
  have h2s := (forwardTube_iff_sq h₂).mp h2
  rw [forwardTube_iff_sq]
  refine ⟨by simp; linarith, ?_⟩
  let v₁ : Fin d → ℝ := fun j => (h₁.2 j).im
  let v₂ : Fin d → ℝ := fun j => (h₂.2 j).im
  have hcs := real_cauchy_schwarz v₁ v₂
  have hprod : (∑ j : Fin d, v₁ j * v₂ j) ≤
      Real.sqrt (realNormSq v₁) * Real.sqrt (realNormSq v₂) := by
    have hnn1 : 0 ≤ realNormSq v₁ := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [← Real.sqrt_mul hnn1]
    exact (le_abs_self _).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs)
  have hsum_sq : realNormSq (fun j => ((h₁.2 + h₂.2) j).im) =
      realNormSq v₁ + 2 * (∑ j : Fin d, v₁ j * v₂ j) + realNormSq v₂ := by
    simp only [realNormSq, Pi.add_apply, Complex.add_im, v₁, v₂]
    have ht : ∀ j : Fin d, ((h₁.2 j).im + (h₂.2 j).im) ^ 2 =
        (h₁.2 j).im ^ 2 + 2 * ((h₁.2 j).im * (h₂.2 j).im) + (h₂.2 j).im ^ 2 := fun j => by ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_sq, Complex.add_re]
  have hr1 : Real.sqrt (realNormSq v₁) < h₁.1.re := h1
  have hr2 : Real.sqrt (realNormSq v₂) < h₂.1.re := h2
  have hmul : Real.sqrt (realNormSq v₁) * Real.sqrt (realNormSq v₂) < h₁.1.re * h₂.1.re :=
    mul_lt_mul'' hr1 hr2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  linarith [h1s.2, h2s.2]

theorem forwardTube_pos_smul {d : ℕ} {c : ℝ} (hc : 0 < c) {h : ℂ × (Fin d → ℂ)}
    (hh : InForwardTube h) :
    InForwardTube ((c : ℂ) * h.1, (c : ℂ) • h.2) := by
  have hs := (forwardTube_iff_sq (h.1, h.2)).mp hh
  rw [forwardTube_iff_sq]
  refine ⟨by rw [Complex.re_ofReal_mul]; exact mul_pos hc hs.1, ?_⟩
  have hnorm : realNormSq (fun j => (((c : ℂ) • h.2) j).im) =
      c ^ 2 * realNormSq (fun j => (h.2 j).im) := by
    simp only [realNormSq, Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, mul_pow,
      ← Finset.mul_sum]
  rw [hnorm, Complex.re_ofReal_mul, mul_pow]
  exact mul_lt_mul_of_pos_left hs.2 (sq_pos_of_pos hc)

theorem forwardTube_orth_invariant {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : Rᵀ * R = 1) {h : ℂ × (Fin d → ℂ)} (hh : InForwardTube h) :
    InForwardTube (h.1, (R.map Complex.ofReal) *ᵥ h.2) := by
  have hs := (forwardTube_iff_sq (h.1, h.2)).mp hh
  rw [forwardTube_iff_sq]
  refine ⟨hs.1, ?_⟩
  have him : (fun j => (((R.map Complex.ofReal) *ᵥ h.2) j).im) =
      R *ᵥ (fun j => (h.2 j).im) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.im_sum,
      Complex.im_ofReal_mul]
  have hnorm : realNormSq (R *ᵥ (fun j => (h.2 j).im)) =
      realNormSq (fun j => (h.2 j).im) := by
    let v : Fin d → ℝ := fun j => (h.2 j).im
    have hstep1 : realNormSq (R *ᵥ v) =
        ∑ i : Fin d, (∑ j : Fin d, R i j * v j) * (∑ k : Fin d, R i k * v k) := by
      simp only [realNormSq, Matrix.mulVec, dotProduct, sq]
    have hstep2 : (∑ i : Fin d, (∑ j : Fin d, R i j * v j) * (∑ k : Fin d, R i k * v k)) =
        ∑ j : Fin d, v j * ∑ k : Fin d, (∑ i : Fin d, Rᵀ j i * R i k) * v k := by
      calc (∑ i : Fin d, (∑ j : Fin d, R i j * v j) * (∑ k : Fin d, R i k * v k))
          = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, (R i j * v j) * (R i k * v k) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        _ = ∑ j : Fin d, ∑ i : Fin d, ∑ k : Fin d, (R i j * v j) * (R i k * v k) :=
              Finset.sum_comm
        _ = ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, (R i j * v j) * (R i k * v k) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ j : Fin d, v j * ∑ k : Fin d, (∑ i : Fin d, Rᵀ j i * R i k) * v k := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by
                simp only [Matrix.transpose_apply]; ring
    have hstep3 : (∑ j : Fin d, v j * ∑ k : Fin d, (∑ i : Fin d, Rᵀ j i * R i k) * v k) =
        ∑ j : Fin d, v j * ((Rᵀ * R) *ᵥ v) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hstep1, hstep2, hstep3, hR, Matrix.one_mulVec]
    dsimp only [v]
    unfold realNormSq
    simp only [sq]
  rw [him, hnorm]
  exact hs.2

theorem forwardTube_re_dot_K_pos {d : ℕ} {h g : ℂ × (Fin d → ℂ)}
    (hh : InForwardTube h) (hg : InK g) :
    0 < (pairDot g h).re := by
  rcases hg with ⟨v, hv, hg1, hg2⟩
  have hre : (pairDot g h).re = h.1.re - ∑ j : Fin d, v j * (h.2 j).im := by
    simp only [pairDot, bilDot, hg1, one_mul, hg2, Complex.add_re, Complex.re_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_assoc]
  have hcs := real_cauchy_schwarz v (fun j => (h.2 j).im)
  have hle : ∑ j : Fin d, v j * (h.2 j).im ≤
      Real.sqrt (realNormSq fun j => (h.2 j).im) := by
    have hsq : (∑ j : Fin d, v j * (h.2 j).im) ^ 2 ≤ realNormSq (fun j => (h.2 j).im) := by
      calc (∑ j : Fin d, v j * (h.2 j).im) ^ 2
          ≤ realNormSq v * realNormSq (fun j => (h.2 j).im) := hcs
        _ ≤ 1 * realNormSq (fun j => (h.2 j).im) :=
            mul_le_mul_of_nonneg_right hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = realNormSq (fun j => (h.2 j).im) := one_mul _
    have h1 := le_abs_self (∑ j : Fin d, v j * (h.2 j).im)
    have h2 : |∑ j : Fin d, v j * (h.2 j).im| ≤ Real.sqrt (realNormSq fun j => (h.2 j).im) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    exact h1.trans h2
  rw [hre]
  unfold InForwardTube at hh
  linarith [hh, hle]

set_option maxHeartbeats 400000 in
theorem forwardTube_dot_self_not_nonpos {d : ℕ} {h : ℂ × (Fin d → ℂ)}
    (hh : InForwardTube h) :
    ¬ ((pairDot h h).im = 0 ∧ (pairDot h h).re ≤ 0) := by
  rintro ⟨him, hre⟩
  have hpos := (forwardTube_iff_sq h).mp hh
  let a : ℝ := h.1.re
  let b : ℝ := h.1.im
  let u : Fin d → ℝ := fun j => (h.2 j).re
  let v : Fin d → ℝ := fun j => (h.2 j).im
  have ha2 : 0 < a ^ 2 - realNormSq v := sub_pos.mpr hpos.2
  have him_eq : a * b + ∑ j : Fin d, u j * v j = 0 := by
    have h1 : (pairDot h h).im = 2 * (a * b + ∑ j : Fin d, u j * v j) := by
      simp only [pairDot, bilDot, Complex.add_im, Complex.mul_im, Complex.im_sum, a, b, u, v]
      have hs : (∑ x : Fin d, ((h.2 x).re * (h.2 x).im + (h.2 x).im * (h.2 x).re)) =
          2 * ∑ x : Fin d, (h.2 x).re * (h.2 x).im := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hs]
      ring
    linarith
  have hab_sq : a ^ 2 * b ^ 2 ≤ realNormSq u * realNormSq v := by
    have h1 : a * b = -(∑ j : Fin d, u j * v j) := eq_neg_of_add_eq_zero_left him_eq
    have h2 : a ^ 2 * b ^ 2 = (∑ j : Fin d, u j * v j) ^ 2 := by
      rw [← mul_pow, h1, neg_sq]
    rw [h2]
    exact real_cauchy_schwarz u v
  have hre_eq : (pairDot h h).re = a ^ 2 - b ^ 2 + realNormSq u - realNormSq v := by
    simp only [pairDot, bilDot, Complex.add_re, Complex.mul_re, Complex.re_sum,
      realNormSq, a, b, u, v, sq]
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hre_pos : 0 < (pairDot h h).re := by
    rw [hre_eq]
    have hu_nn : 0 ≤ realNormSq u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmul_pos : 0 < (a ^ 2 - realNormSq v) * (a ^ 2 + realNormSq u) :=
      mul_pos ha2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hpos.1) hu_nn)
    have hmul_le : (a ^ 2 - realNormSq v) * (a ^ 2 + realNormSq u) ≤
        a ^ 2 * (a ^ 2 - b ^ 2 + realNormSq u - realNormSq v) := by
      nlinarith
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos hpos.1
    nlinarith
  linarith [hre, hre_pos]

theorem forwardTube_K_decomposition {d : ℕ} {h : ℂ × (Fin d → ℂ)}
    (hh : InForwardTube h) :
    ∃ (m : ℕ) (ζ : Fin m → ℂ) (g : Fin m → ℂ × (Fin d → ℂ)),
      (∀ r, 0 < (ζ r).re) ∧ (∀ r, InK (g r)) ∧
        h.1 = ∑ r : Fin m, ζ r * (g r).1 ∧
        h.2 = ∑ r : Fin m, ζ r • (g r).2 := by
  let a : ℝ := h.1.re
  let b : ℝ := h.1.im
  let u : Fin d → ℝ := fun j => (h.2 j).re
  let v : Fin d → ℝ := fun j => (h.2 j).im
  have ha_gt : Real.sqrt (realNormSq v) < a := hh
  let δ : ℝ := (a - Real.sqrt (realNormSq v)) / (4 * d + 2)
  have hδ : 0 < δ := div_pos (sub_pos.mpr ha_gt) (by positivity)
  let a' : ℝ := a - (2 * d + 1) * δ
  have ha'_eq : a' = (a + Real.sqrt (realNormSq v)) / 2 := by
    dsimp [a', δ]
    field_simp
    ring
  have ha'_gt : Real.sqrt (realNormSq v) < a' := by linarith
  have ha'_pos : 0 < a' := lt_of_le_of_lt (Real.sqrt_nonneg _) ha'_gt
  let g₀ : ℂ × (Fin d → ℂ) := (1, fun k => Complex.I * ((v k / a' : ℝ) : ℂ))
  have hg₀ : InK g₀ := by
    refine ⟨fun k => v k / a', ?_, rfl, fun k => rfl⟩
    have hnorm : realNormSq (fun k => v k / a') = realNormSq v / a' ^ 2 := by
      simp only [realNormSq, div_pow, ← Finset.sum_div]
    rw [hnorm, div_le_one (sq_pos_of_pos ha'_pos)]
    have hsq : Real.sqrt (realNormSq v) ^ 2 ≤ a' ^ 2 := by
      nlinarith [Real.sqrt_nonneg (realNormSq v)]
    have hnn : 0 ≤ realNormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rwa [Real.sq_sqrt hnn] at hsq
  let g₁ : ℂ × (Fin d → ℂ) := (1, 0)
  have hg₁ : InK g₁ := ⟨0, by simp [realNormSq], rfl, fun _ => by simp [g₁]⟩
  let gP : Fin d → ℂ × (Fin d → ℂ) := fun k => (1, fun j => if j = k then Complex.I else 0)
  let gM : Fin d → ℂ × (Fin d → ℂ) := fun k => (1, fun j => if j = k then -Complex.I else 0)
  have hgP : ∀ k, InK (gP k) := fun k =>
    ⟨fun j => if j = k then 1 else 0, by simp [realNormSq], rfl, fun j => by
      by_cases hjk : j = k <;> simp [gP, hjk]⟩
  have hgM : ∀ k, InK (gM k) := fun k =>
    ⟨fun j => if j = k then -1 else 0, by simp [realNormSq], rfl, fun j => by
      by_cases hjk : j = k <;> simp [gM, hjk]⟩
  let m := 2 + 2 * d
  let eIdx : Fin m ≃ Unit ⊕ Unit ⊕ (Fin d ⊕ Fin d) :=
    { toFun := fun r =>
        if h0 : (r : ℕ) = 0 then Sum.inl ()
        else if h1 : (r : ℕ) = 1 then Sum.inr (Sum.inl ())
        else if h2 : (r : ℕ) < 2 + d then Sum.inr (Sum.inr (Sum.inl ⟨(r : ℕ) - 2, by omega⟩))
        else Sum.inr (Sum.inr (Sum.inr ⟨(r : ℕ) - (2 + d), by omega⟩))
      invFun := fun s => match s with
        | Sum.inl () => ⟨0, by omega⟩
        | Sum.inr (Sum.inl ()) => ⟨1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inl k)) => ⟨2 + (k : ℕ), by omega⟩
        | Sum.inr (Sum.inr (Sum.inr k)) => ⟨2 + d + (k : ℕ), by omega⟩
      left_inv := fun r => by
        by_cases h0 : (r : ℕ) = 0
        · simp [h0, Fin.ext_iff]
        · by_cases h1 : (r : ℕ) = 1
          · simp [h0, h1, Fin.ext_iff]
          · by_cases h2 : (r : ℕ) < 2 + d
            · apply Fin.ext; simp [h0, h1, h2]; omega
            · apply Fin.ext; simp [h0, h1, h2]
              have hlt : (r : ℕ) < 2 + 2 * d := r.isLt
              omega
      right_inv := fun s => by
        rcases s with ⟨⟩ | (⟨⟩ | (k | k)) <;>
          (dsimp only; split_ifs <;> (try simp [Fin.ext_iff, *]) <;> omega) }
  let ζ₀ : Unit ⊕ Unit ⊕ (Fin d ⊕ Fin d) → ℂ
    | Sum.inl () => (a' : ℂ)
    | Sum.inr (Sum.inl ()) => (δ : ℂ) + Complex.I * (b : ℂ)
    | Sum.inr (Sum.inr (Sum.inl k)) => (δ : ℂ) - Complex.I * ((u k / 2 : ℝ) : ℂ)
    | Sum.inr (Sum.inr (Sum.inr k)) => (δ : ℂ) + Complex.I * ((u k / 2 : ℝ) : ℂ)
  let g₀' : Unit ⊕ Unit ⊕ (Fin d ⊕ Fin d) → ℂ × (Fin d → ℂ)
    | Sum.inl () => g₀
    | Sum.inr (Sum.inl ()) => g₁
    | Sum.inr (Sum.inr (Sum.inl k)) => gP k
    | Sum.inr (Sum.inr (Sum.inr k)) => gM k
  refine ⟨m, ζ₀ ∘ eIdx, g₀' ∘ eIdx, ?_, ?_, ?_, ?_⟩
  · intro r
    dsimp [Function.comp]
    rcases eIdx r with ⟨⟩ | (⟨⟩ | (k | k)) <;> simp [ζ₀, ha'_pos, hδ]
  · intro r
    dsimp [Function.comp]
    rcases eIdx r with ⟨⟩ | (⟨⟩ | (k | k))
    · exact hg₀
    · exact hg₁
    · exact hgP k
    · exact hgM k
  · have hsum1 : (∑ r : Fin m, (ζ₀ ∘ eIdx) r * ((g₀' ∘ eIdx) r).1) =
        ∑ s : Unit ⊕ Unit ⊕ (Fin d ⊕ Fin d), ζ₀ s * (g₀' s).1 :=
      Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
    rw [hsum1, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    simp only [ζ₀, g₀', g₀, g₁, gP, gM, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply Complex.ext
    · simp [a', a]
      ring
    · simp [b]
  · have hsum2 : (∑ r : Fin m, (ζ₀ ∘ eIdx) r • ((g₀' ∘ eIdx) r).2) =
        ∑ s : Unit ⊕ Unit ⊕ (Fin d ⊕ Fin d), ζ₀ s • (g₀' s).2 :=
      Fintype.sum_equiv eIdx _ _ (fun _ => rfl)
    rw [hsum2, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    ext j
    simp only [ζ₀, g₀', g₀, g₁, gP, gM, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, mul_ite, mul_neg]
    have hsumP : (∑ k : Fin d, if j = k then ((δ : ℂ) - Complex.I * ((u k / 2 : ℝ) : ℂ)) * Complex.I
        else 0) = ((δ : ℂ) - Complex.I * ((u j / 2 : ℝ) : ℂ)) * Complex.I := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsumM : (∑ k : Fin d, if j = k then -(((δ : ℂ) + Complex.I * ((u k / 2 : ℝ) : ℂ)) * Complex.I)
        else 0) = -(((δ : ℂ) + Complex.I * ((u j / 2 : ℝ) : ℂ)) * Complex.I) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsumP, hsumM]
    have h1 : (a' : ℂ) * (Complex.I * ((v j / a' : ℝ) : ℂ)) = Complex.I * (v j : ℂ) := by
      push_cast; field_simp [ha'_pos.ne']
    have h2 : ((δ : ℂ) - Complex.I * ((u j / 2 : ℝ) : ℂ)) * Complex.I +
        -((δ : ℂ) + Complex.I * ((u j / 2 : ℝ) : ℂ)) * Complex.I = (u j : ℂ) := by
      push_cast
      linear_combination -(u j : ℂ) * Complex.I_sq
    have h3 : (u j : ℂ) + Complex.I * (v j : ℂ) = h.2 j := by
      apply Complex.ext <;> simp [u, v]
    rw [← h3, ← h1, ← h2]
    ring

theorem factor_pair_ne_zero {d : ℕ} {s s' : ℂ × (Fin d → ℂ)}
    (hs : InD s) (hs' : InD s') {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 + (ε : ℂ) * pairDot s s' ≠ 0 := by
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp
  · have hsum : InForwardTube (s.1 + s'.1, s.2 + s'.2) := forwardTube_add hs.2 hs'.2
    have hnot := forwardTube_dot_self_not_nonpos hsum
    have hpair : pairDot (s.1 + s'.1, s.2 + s'.2) (s.1 + s'.1, s.2 + s'.2) =
        2 + 2 * pairDot s s' := by
      have hs1 : pairDot s s = 1 := hs.1
      have hs2 : pairDot s' s' = 1 := hs'.1
      have hcomm : pairDot s' s = pairDot s s' := by
        simp only [pairDot, bilDot, mul_comm]
      have hexp : pairDot (s.1 + s'.1, s.2 + s'.2) (s.1 + s'.1, s.2 + s'.2) =
          pairDot s s + 2 * pairDot s s' + pairDot s' s' := by
        simp only [pairDot, bilDot, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
        have hcs : ∑ j : Fin d, s'.2 j * s.2 j = ∑ j : Fin d, s.2 j * s'.2 j :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hcs]
        ring
      rw [hexp, hs1, hs2]
      ring
    intro h0
    have hval : pairDot s s' = -((ε : ℂ)⁻¹) := by
      have h1 : (ε : ℂ) * pairDot s s' = -1 := eq_neg_of_add_eq_zero_right h0
      have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hεpos.ne'
      calc pairDot s s' = (ε : ℂ)⁻¹ * ((ε : ℂ) * pairDot s s') := by
            rw [← mul_assoc, inv_mul_cancel₀ hεC, one_mul]
        _ = -((ε : ℂ)⁻¹) := by rw [h1, mul_neg, mul_one]
    apply hnot
    rw [hpair, hval]
    constructor
    · simp
    · simp only [Complex.add_re, Complex.neg_re, Complex.inv_re,
        Complex.ofReal_re, Complex.normSq_ofReal,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      have hle : 1 ≤ ε⁻¹ := (one_le_inv₀ hεpos).mpr hε1
      have hinv : ε / (ε * ε) = ε⁻¹ := by field_simp [hεpos.ne']
      rw [hinv]
      linarith

theorem factor_field_ne_zero {d : ℕ} {s g : ℂ × (Fin d → ℂ)} {ζ : ℂ}
    (hs : InD s) (hg : InK g) (hζ : 0 < ζ.re) :
    1 + ζ * pairDot g s ≠ 0 := by
  have hgs : 0 < (pairDot g s).re := forwardTube_re_dot_K_pos hs.2 hg
  intro h0
  have hprod : pairDot g s = -ζ⁻¹ := by
    have hζ0 : ζ ≠ 0 := fun h => by rw [h, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
    have h1 : ζ * pairDot g s = -1 := eq_neg_of_add_eq_zero_right h0
    calc pairDot g s = ζ⁻¹ * (ζ * pairDot g s) := by
          rw [← mul_assoc, inv_mul_cancel₀ hζ0, one_mul]
      _ = -ζ⁻¹ := by rw [h1, mul_neg, mul_one]
  have hre : (pairDot g s).re ≤ 0 := by
    rw [hprod, Complex.neg_re, Complex.inv_re]
    have hnn : 0 ≤ ζ.re / Complex.normSq ζ := div_nonneg hζ.le (Complex.normSq_nonneg ζ)
    linarith
  linarith

def stereoX0 {d : ℕ} (q : Fin d → ℂ) : ℂ :=
  1 + bilDot q q

def stereoX {d : ℕ} (q : Fin d → ℂ) : ℂ × (Fin d → ℂ) :=
  (1 - bilDot q q, (2 : ℂ) • q)

theorem stereo_sphere_cone {d : ℕ} (q : Fin d → ℂ) :
    pairDot (stereoX q) (stereoX q) = (stereoX0 q) ^ 2 := by
  simp only [pairDot, stereoX, stereoX0, bilDot, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ j : Fin d, (2 * q j) * (2 * q j)) = 4 * ∑ j : Fin d, q j * q j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

def lieNormSq {d : ℕ} (q : Fin d → ℂ) : ℝ :=
  complexNormSq q + Real.sqrt (complexNormSq q ^ 2 - Complex.normSq (bilDot q q))

private theorem lie_cauchy_schwarz {d : ℕ} (q : Fin d → ℂ) :
    let u := realNormSq (fun j => (q j).re)
    let v := realNormSq (fun j => (q j).im)
    let w := ∑ j : Fin d, (q j).re * (q j).im
    w ^ 2 ≤ u * v ∧
      complexNormSq q = u + v ∧
      Complex.normSq (bilDot q q) = (u - v) ^ 2 + 4 * w ^ 2 ∧
      complexNormSq q ^ 2 - Complex.normSq (bilDot q q) = 4 * (u * v - w ^ 2) := by
  intro u v w
  have hcs := real_cauchy_schwarz (fun j => (q j).re) (fun j => (q j).im)
  have hcn : complexNormSq q = u + v := by
    simp only [complexNormSq, realNormSq, Complex.normSq_apply, u, v, Finset.sum_add_distrib, sq]
  have hQre : (bilDot q q).re = u - v := by
    simp only [bilDot, Complex.re_sum, Complex.mul_re, realNormSq, u, v, sq,
      ← Finset.sum_sub_distrib]
  have hQim : (bilDot q q).im = 2 * w := by
    simp only [bilDot, Complex.im_sum, Complex.mul_im, w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hQns : Complex.normSq (bilDot q q) = (u - v) ^ 2 + 4 * w ^ 2 := by
    rw [Complex.normSq_apply, hQre, hQim]
    ring
  have hdiff : complexNormSq q ^ 2 - Complex.normSq (bilDot q q) = 4 * (u * v - w ^ 2) := by
    rw [hcn, hQns]
    ring
  exact ⟨hcs, hcn, hQns, hdiff⟩

theorem lieBall_iff_forwardTube {d : ℕ} (q : Fin d → ℂ) (hX0 : stereoX0 q ≠ 0) :
    let s : ℂ × (Fin d → ℂ) := ((stereoX q).1 / stereoX0 q, (stereoX0 q)⁻¹ • (stereoX q).2)
    InForwardTube s ↔ lieNormSq q < 1 := by
  intro s
  have hcs_data := lie_cauchy_schwarz q
  let u := realNormSq (fun j => (q j).re)
  let v := realNormSq (fun j => (q j).im)
  let w := ∑ j : Fin d, (q j).re * (q j).im
  have hcs : w ^ 2 ≤ u * v := hcs_data.1
  have hcn : complexNormSq q = u + v := hcs_data.2.1
  have hQns : Complex.normSq (bilDot q q) = (u - v) ^ 2 + 4 * w ^ 2 := hcs_data.2.2.1
  have hdisc : complexNormSq q ^ 2 - Complex.normSq (bilDot q q) = 4 * (u * v - w ^ 2) :=
    hcs_data.2.2.2
  let δ : ℝ := Real.sqrt (u * v - w ^ 2)
  have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = u * v - w ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hcs)
  have hlie_eq : lieNormSq q = u + v + 2 * δ := by
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    unfold lieNormSq
    rw [hdisc, hcn, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  let r₁ : ℝ := u + v + 2 * δ
  let r₂ : ℝ := u + v - 2 * δ
  have hr₂_nn : 0 ≤ r₂ := by
    dsimp [r₂]
    have h4 : (2 * δ) ^ 2 ≤ (u + v) ^ 2 := by
      rw [mul_pow, hδ_sq]
      nlinarith [sq_nonneg (u - v)]
    have hu_nn : 0 ≤ u := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hv_nn : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hr₂_le : r₂ ≤ r₁ := by linarith
  have hprod_r : r₁ * r₂ = Complex.normSq (bilDot q q) := by
    dsimp [r₁, r₂]
    rw [hQns]
    calc (u + v + 2 * δ) * (u + v - 2 * δ) = (u + v) ^ 2 - 4 * δ ^ 2 := by ring
      _ = (u + v) ^ 2 - 4 * (u * v - w ^ 2) := by rw [hδ_sq]
      _ = (u - v) ^ 2 + 4 * w ^ 2 := by ring
  have hX0_ns : Complex.normSq (stereoX0 q) = (1 + u - v) ^ 2 + 4 * w ^ 2 := by
    have hQre : (bilDot q q).re = u - v := by
      simp only [bilDot, Complex.re_sum, Complex.mul_re, realNormSq, u, v, sq,
        ← Finset.sum_sub_distrib]
    have hQim : (bilDot q q).im = 2 * w := by
      simp only [bilDot, Complex.im_sum, Complex.mul_im, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [stereoX0, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, hQre, hQim, zero_add]
    ring
  have hX0_pos : 0 < Complex.normSq (stereoX0 q) := Complex.normSq_pos.mpr hX0
  have hs1_re : s.1.re = (1 - Complex.normSq (bilDot q q)) / Complex.normSq (stereoX0 q) := by
    dsimp [s, stereoX, stereoX0]
    rw [Complex.div_re, Complex.normSq_apply (1 + bilDot q q),
      Complex.normSq_apply (bilDot q q)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, zero_add, zero_sub]
    ring
  have hsperp_im : realNormSq (fun j => (s.2 j).im) =
      4 * (v * (1 + u - v) ^ 2 + 4 * u * w ^ 2 - 4 * w ^ 2 * (1 + u - v)) /
        Complex.normSq (stereoX0 q) ^ 2 := by
    have hQre : (bilDot q q).re = u - v := by
      simp only [bilDot, Complex.re_sum, Complex.mul_re, realNormSq, u, v, sq,
        ← Finset.sum_sub_distrib]
    have hQim : (bilDot q q).im = 2 * w := by
      simp only [bilDot, Complex.im_sum, Complex.mul_im, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hj_im : ∀ j : Fin d, (s.2 j).im =
        2 * ((1 + u - v) * (q j).im - (2 * w) * (q j).re) / Complex.normSq (stereoX0 q) := by
      intro j
      dsimp [s, stereoX]
      rw [show (stereoX0 q)⁻¹ * (2 * q j) = (2 * q j) / stereoX0 q by ring,
        Complex.div_im, Complex.mul_re, Complex.mul_im]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero,
        stereoX0, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        hQre, hQim, zero_add]
      ring
    simp only [realNormSq, hj_im, div_pow, ← Finset.sum_div]
    congr 1
    have hterm : ∀ j : Fin d,
        (2 * ((1 + u - v) * (q j).im - 2 * w * (q j).re)) ^ 2 =
          4 * ((1 + u - v) ^ 2 * (q j).im ^ 2 + 4 * w ^ 2 * (q j).re ^ 2 -
            4 * w * (1 + u - v) * ((q j).re * (q j).im)) := fun j => by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change 4 * ((1 + u - v) ^ 2 * v + 4 * w ^ 2 * u - 4 * w * (1 + u - v) * w) = _
    ring
  have hpoly_id : (1 - Complex.normSq (bilDot q q)) ^ 2 -
      4 * (v * (1 + u - v) ^ 2 + 4 * u * w ^ 2 - 4 * w ^ 2 * (1 + u - v)) =
      Complex.normSq (stereoX0 q) * ((1 - r₁) * (1 - r₂)) := by
    rw [hQns, hX0_ns]
    have hprod_factor : (1 - r₁) * (1 - r₂) = (1 - u - v) ^ 2 - 4 * (u * v - w ^ 2) := by
      dsimp [r₁, r₂]
      calc (1 - (u + v + 2 * δ)) * (1 - (u + v - 2 * δ))
          = (1 - u - v) ^ 2 - 4 * δ ^ 2 := by ring
        _ = (1 - u - v) ^ 2 - 4 * (u * v - w ^ 2) := by rw [hδ_sq]
    rw [hprod_factor]
    ring
  have hdiff_sq : s.1.re ^ 2 - realNormSq (fun j => (s.2 j).im) =
      ((1 - r₁) * (1 - r₂)) / Complex.normSq (stereoX0 q) := by
    rw [hs1_re, hsperp_im, div_pow, ← sub_div, hpoly_id]
    field_simp [hX0_pos.ne']
  rw [forwardTube_iff_sq, hlie_eq]
  change (0 < s.1.re ∧ realNormSq (fun j => (s.2 j).im) < s.1.re ^ 2) ↔ r₁ < 1
  constructor
  · rintro ⟨hs1_pos, hs_lt⟩
    have h1_Q : Complex.normSq (bilDot q q) < 1 := by
      rw [hs1_re, div_pos_iff_of_pos_right hX0_pos] at hs1_pos
      linarith
    have hprod_lt1 : r₁ * r₂ < 1 := by linarith [hprod_r]
    have hpos_prod : 0 < (1 - r₁) * (1 - r₂) := by
      have hdiff_pos : 0 < s.1.re ^ 2 - realNormSq (fun j => (s.2 j).im) := sub_pos.mpr hs_lt
      rw [hdiff_sq, div_pos_iff_of_pos_right hX0_pos] at hdiff_pos
      exact hdiff_pos
    have hr₂_lt1 : r₂ < 1 := by
      by_contra hr₂_ge
      push Not at hr₂_ge
      have h1 : 1 ≤ r₁ := le_trans hr₂_ge hr₂_le
      nlinarith
    have h1r₂_pos : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt1
    have h1r₁_pos : 0 < 1 - r₁ := (mul_pos_iff_of_pos_right h1r₂_pos).mp hpos_prod
    linarith
  · intro hr₁_lt
    have hr₂_lt : r₂ < 1 := lt_of_le_of_lt hr₂_le hr₁_lt
    have hprod_lt1 : r₁ * r₂ < 1 := by
      rcases eq_or_lt_of_le hr₂_nn with hr20 | hr2pos
      · rw [← hr20, mul_zero]; norm_num
      · exact lt_of_le_of_lt (mul_le_of_le_one_left hr2pos.le hr₁_lt.le) hr₂_lt
    have hs1_pos : 0 < s.1.re := by
      rw [hs1_re, div_pos_iff_of_pos_right hX0_pos, ← hprod_r]
      linarith
    have hs_lt : realNormSq (fun j => (s.2 j).im) < s.1.re ^ 2 := by
      rw [← sub_pos, hdiff_sq, div_pos_iff_of_pos_right hX0_pos]
      exact mul_pos (sub_pos.mpr hr₁_lt) (sub_pos.mpr hr₂_lt)
    exact ⟨hs1_pos, hs_lt⟩

theorem lieNorm_d2_eq_bidisc (q : Fin 2 → ℂ) :
    lieNormSq q = max (Complex.normSq (q 0 + Complex.I * q 1))
      (Complex.normSq (q 0 - Complex.I * q 1)) := by
  have h1 : complexNormSq q = Complex.normSq (q 0) + Complex.normSq (q 1) := by
    simp [complexNormSq, Fin.sum_univ_two]
  have h2 : bilDot q q = q 0 ^ 2 + q 1 ^ 2 := by
    simp [bilDot, Fin.sum_univ_two, sq]
  let c : ℝ := (q 0).re * (q 1).im - (q 0).im * (q 1).re
  have hdisc : complexNormSq q ^ 2 - Complex.normSq (bilDot q q) = (2 * c) ^ 2 := by
    rw [h1, h2]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, sq,
      Complex.mul_re, Complex.mul_im]
    dsimp [c]
    ring
  have hsqrt : Real.sqrt (complexNormSq q ^ 2 - Complex.normSq (bilDot q q)) = 2 * |c| := by
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp : Complex.normSq (q 0 + Complex.I * q 1) =
      Complex.normSq (q 0) + Complex.normSq (q 1) - 2 * c := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, c]
    ring
  have hm : Complex.normSq (q 0 - Complex.I * q 1) =
      Complex.normSq (q 0) + Complex.normSq (q 1) + 2 * c := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, c]
    ring
  unfold lieNormSq
  rw [hsqrt, h1, hp, hm]
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc, max_eq_right (by linarith)]
  · rw [abs_of_neg hc, max_eq_left (by linarith)]
    ring

end ForwardTubeAndLieBall

section FlatTubeAndDeg1Grace

def lorentzDot {D : ℕ} (ξ ξ' : ℂ × (Fin (D - 1) → ℂ)) : ℂ :=
  -(ξ.1 * ξ'.1) + bilDot ξ.2 ξ'.2

def iotaMap {d : ℕ} (ξ : ℂ × (Fin d → ℂ)) : ℂ × (Fin d → ℂ) :=
  (-Complex.I * ξ.1, ξ.2)

theorem iotaMap_dot {d : ℕ} (ξ ξ' : ℂ × (Fin d → ℂ)) :
    pairDot (iotaMap ξ) (iotaMap ξ') = -(ξ.1 * ξ'.1) + bilDot ξ.2 ξ'.2 := by
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [pairDot, iotaMap]
  linear_combination (ξ.1 * ξ'.1) * hI2

def flatTubeY0 {d : ℕ} (v : ℂ × (Fin d → ℂ)) : ℂ :=
  1 + (1 / 4 : ℂ) * (-(v.1 * v.1) + bilDot v.2 v.2)

def flatTubeY {d : ℕ} (σ v : ℂ × (Fin d → ℂ)) : ℂ × (Fin d → ℂ) :=
  let κ := (1 / 4 : ℂ) * (-(v.1 * v.1) + bilDot v.2 v.2)
  iotaMap ((1 - κ) * σ.1 + v.1, (1 - κ) • σ.2 + v.2)

theorem flatTube_on_complexSphere {d : ℕ} (σ v : ℂ × (Fin d → ℂ))
    (hσ : -(σ.1 * σ.1) + bilDot σ.2 σ.2 = 1)
    (hvσ : -(v.1 * σ.1) + bilDot v.2 σ.2 = 0) :
    pairDot (flatTubeY σ v) (flatTubeY σ v) = (flatTubeY0 v) ^ 2 := by
  let κ := (1 / 4 : ℂ) * (-(v.1 * v.1) + bilDot v.2 v.2)
  have hb1 : bilDot ((1 - κ) • σ.2 + v.2) ((1 - κ) • σ.2 + v.2) =
      (1 - κ) ^ 2 * bilDot σ.2 σ.2 + 2 * (1 - κ) * bilDot v.2 σ.2 + bilDot v.2 v.2 := by
    simp only [bilDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcomm : ∑ j : Fin d, σ.2 j * v.2 j = ∑ j : Fin d, v.2 j * σ.2 j :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hfact1 : ∑ x : Fin d, (1 - κ) * σ.2 x * ((1 - κ) * σ.2 x) =
        (1 - κ) ^ 2 * ∑ j : Fin d, σ.2 j * σ.2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have hfact2 : ∑ x : Fin d, v.2 x * ((1 - κ) * σ.2 x) =
        (1 - κ) * ∑ j : Fin d, v.2 j * σ.2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have hfact3 : ∑ x : Fin d, (1 - κ) * σ.2 x * v.2 x =
        (1 - κ) * ∑ j : Fin d, v.2 j * σ.2 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [hfact1, hfact2, hfact3]
    ring
  unfold flatTubeY flatTubeY0
  rw [iotaMap_dot]
  dsimp only
  rw [hb1]
  have h1 : -(((1 - κ) * σ.1 + v.1) * ((1 - κ) * σ.1 + v.1)) +
      ((1 - κ) ^ 2 * bilDot σ.2 σ.2 + 2 * (1 - κ) * bilDot v.2 σ.2 + bilDot v.2 v.2) =
      (1 - κ) ^ 2 * (-(σ.1 * σ.1) + bilDot σ.2 σ.2) +
        2 * (1 - κ) * (-(v.1 * σ.1) + bilDot v.2 σ.2) + (-(v.1 * v.1) + bilDot v.2 v.2) := by
    ring
  rw [h1, hσ, hvσ, mul_one, mul_zero, add_zero]
  have hκ : -(v.1 * v.1) + bilDot v.2 v.2 = 4 * κ := by dsimp [κ]; ring
  rw [hκ]
  ring

theorem grace_deg1_mean_ne_zero {d : ℕ} (hd : 1 ≤ d) (c a₁ : ℂ) (aPerp : Fin d → ℂ)
    (hnozero : ∀ q : Fin d → ℂ, lieNormSq q ≤ 1 →
      c * stereoX0 q + a₁ * (stereoX q).1 + bilDot aPerp (stereoX q).2 ≠ 0) :
    c ≠ 0 := by
  intro hc0
  subst hc0
  let i₀ : Fin d := ⟨0, hd⟩
  have hq0 : lieNormSq (0 : Fin d → ℂ) ≤ 1 := by
    simp [lieNormSq, complexNormSq, bilDot]
  have ha₁ : a₁ ≠ 0 := by
    intro ha0
    apply hnozero 0 hq0
    simp [stereoX, bilDot, ha0]
  let a₂ : ℂ := aPerp i₀
  let γ : ℂ := a₂ / a₁
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (2 * γ) * Polynomial.X - 1
  have hP_deg : P.degree ≠ 0 := by
    have h2 : P.coeff 2 = 1 := by simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hpos : 0 < P.natDegree :=
      lt_of_lt_of_le (by decide : 0 < 2) (Polynomial.le_natDegree_of_ne_zero (by rw [h2]; exact one_ne_zero))
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hpos)
  obtain ⟨ζ₁, hζ₁⟩ := IsAlgClosed.exists_root P hP_deg
  have hζ₁_eq : ζ₁ ^ 2 - 2 * γ * ζ₁ - 1 = 0 := by
    simpa [P, Polynomial.IsRoot.def] using hζ₁
  let ζ₂ : ℂ := 2 * γ - ζ₁
  have hζ₂_eq : ζ₂ ^ 2 - 2 * γ * ζ₂ - 1 = 0 := by
    dsimp [ζ₂]
    linear_combination hζ₁_eq
  have hprod : ζ₁ * ζ₂ = -1 := by
    dsimp [ζ₂]
    linear_combination -hζ₁_eq
  have hnorm_prod : ‖ζ₁‖ * ‖ζ₂‖ = 1 := by
    rw [← norm_mul, hprod, norm_neg, norm_one]
  have hle1 : ‖ζ₁‖ ≤ 1 ∨ ‖ζ₂‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have : 1 < ‖ζ₁‖ * ‖ζ₂‖ := by nlinarith [norm_nonneg ζ₁, norm_nonneg ζ₂]
    linarith
  have hcheck : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ζ ^ 2 - 2 * γ * ζ - 1 = 0 → False := by
    intro ζ hζ_norm hζ_eq
    let q : Fin d → ℂ := fun i => if i = i₀ then ζ else 0
    have hcn : complexNormSq q = Complex.normSq ζ := by
      unfold complexNormSq
      rw [Finset.sum_eq_single i₀]
      · simp [q]
      · intro i _ hi; simp [q, hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hbil : bilDot q q = ζ ^ 2 := by
      unfold bilDot
      rw [Finset.sum_eq_single i₀]
      · simp [q, sq]
      · intro i _ hi; simp [q, hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hlie : lieNormSq q = ‖ζ‖ ^ 2 := by
      unfold lieNormSq
      rw [hcn, hbil]
      have hsq : Complex.normSq (ζ ^ 2) = Complex.normSq ζ ^ 2 := by
        rw [sq, Complex.normSq_mul, sq]
      rw [hsq, sub_self, Real.sqrt_zero, add_zero]
      have h1 : ‖ζ * star ζ‖ = Complex.normSq ζ := by
        rw [RCLike.star_def, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Complex.normSq_nonneg ζ)]
      rw [norm_mul, norm_star, ← sq] at h1
      exact h1.symm
    have hlie_le : lieNormSq q ≤ 1 := by rw [hlie]; nlinarith [norm_nonneg ζ]
    apply hnozero q hlie_le
    have hperp : bilDot aPerp (stereoX q).2 = 2 * a₂ * ζ := by
      simp only [bilDot, stereoX, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · simp [q, a₂]; ring
      · intro i _ hi; simp [q, hi]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    rw [zero_mul, zero_add, hperp]
    simp only [stereoX, hbil]
    have ha₂ : a₂ = a₁ * γ := (mul_div_cancel₀ a₂ ha₁).symm
    rw [ha₂]
    calc a₁ * (1 - ζ ^ 2) + 2 * (a₁ * γ) * ζ
        = -a₁ * (ζ ^ 2 - 2 * γ * ζ - 1) := by ring
      _ = 0 := by rw [hζ_eq, mul_zero]
  exact hle1.elim (fun h => hcheck ζ₁ h hζ₁_eq) (fun h => hcheck ζ₂ h hζ₂_eq)

theorem laplacianEigenvalue_strict_gap {D k : ℕ} (hD : 1 ≤ D) (hk : 2 ≤ k) :
    D - 1 < k * (k + D - 2) := by
  have h1 : 2 * (2 + D - 2) ≤ k * (k + D - 2) :=
    Nat.mul_le_mul hk (Nat.sub_le_sub_right (Nat.add_le_add_right hk D) 2)
  have h2D : 2 + D - 2 = D := by omega
  rw [h2D] at h1
  have hlt : D - 1 < 2 * D := by
    have hsub := Nat.sub_lt hD Nat.one_pos
    omega
  exact Nat.lt_of_lt_of_le hlt h1

end FlatTubeAndDeg1Grace

section AnisotropicSVDAndNewmanCumulants

def spinSign (b : Bool) : ℝ :=
  if b then -1 else 1

theorem diag_interval_convex_comb_signs {d : ℕ} (k : Fin d → ℝ)
    (hk : ∀ i, -1 ≤ k i ∧ k i ≤ 1) :
    let μ : (Fin d → Bool) → ℝ := fun s =>
      ∏ i : Fin d, if s i then (1 - k i) / 2 else (1 + k i) / 2
    (∀ s, 0 ≤ μ s) ∧
      (∑ s : Fin d → Bool, μ s = 1) ∧
      Matrix.diagonal k = ∑ s : Fin d → Bool, μ s • Matrix.diagonal (fun i => spinSign (s i)) ∧
      (∀ s : Fin d → Bool,
        (Matrix.diagonal (fun i => spinSign (s i)))ᵀ *
          Matrix.diagonal (fun i => spinSign (s i)) = 1) := by
  intro μ
  have hnonneg : ∀ s, 0 ≤ μ s := fun s =>
    Finset.prod_nonneg fun i _ => by
      cases s i <;> simp <;> linarith [(hk i).1, (hk i).2]
  have hsum1 : ∑ s : Fin d → Bool, μ s = 1 := by
    have hprod : (∑ s : Fin d → Bool, μ s) =
        ∏ i : Fin d, ∑ b : Bool, if b then (1 - k i) / 2 else (1 + k i) / 2 :=
      (Fintype.prod_sum (fun i (b : Bool) => if b = true then (1 - k i) / 2 else (1 + k i) / 2)).symm
    rw [hprod]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.sum_bool]
    simp; ring
  have hdiag : Matrix.diagonal k =
      ∑ s : Fin d → Bool, μ s • Matrix.diagonal (fun i => spinSign (s i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hsum_entry :
          (∑ s : Fin d → Bool, μ s • Matrix.diagonal (fun r => spinSign (s r))) i i =
            ∑ s : Fin d → Bool, μ s * spinSign (s i) := by
        simp [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.diagonal_apply_eq, hsum_entry]
      have hfactor : ∀ s : Fin d → Bool,
          μ s * spinSign (s i) =
            ∏ r : Fin d, (if r = i then spinSign (s r) else 1) *
              (if s r then (1 - k r) / 2 else (1 + k r) / 2) := by
        intro s
        dsimp [μ]
        rw [Finset.prod_mul_distrib, mul_comm]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp
        · intro r _ hri; simp [hri]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun r b =>
        (if r = i then spinSign b else 1) * (if b then (1 - k r) / 2 else (1 + k r) / 2))]
      rw [Finset.prod_eq_single i]
      · rw [Fintype.sum_bool]
        simp [spinSign]; ring
      · intro r _ hri
        rw [Fintype.sum_bool]
        simp [hri]; ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [Matrix.diagonal_apply, hij]
  have horth : ∀ s : Fin d → Bool,
      (Matrix.diagonal (fun i => spinSign (s i)))ᵀ *
        Matrix.diagonal (fun i => spinSign (s i)) = 1 := by
    intro s
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal_apply, spinSign]
      cases s i <;> norm_num
    · simp [Matrix.diagonal_apply, hij]
  exact ⟨hnonneg, hsum1, hdiag, horth⟩

def hadamardMag {m : ℕ} (y : Fin m → ℝ) (h : ℝ) : ℝ :=
  ∑ j : Fin m, (2 * h) / (h ^ 2 + y j ^ 2)

theorem newman_magnetization_antitone_and_chi_bound {m : ℕ} (y : Fin m → ℝ)
    (hy : ∀ j, 0 < y j) :
    AntitoneOn (fun h : ℝ => hadamardMag y h / h) (Set.Ioi 0) ∧
      ∀ {h : ℝ}, 0 < h →
        ∃ χ : ℝ, HasDerivAt (hadamardMag y) χ h ∧ χ ≤ hadamardMag y h / h := by
  have hdiv_eq : ∀ {h : ℝ}, 0 < h →
      hadamardMag y h / h = ∑ j : Fin m, 2 / (h ^ 2 + y j ^ 2) := by
    intro h hh
    unfold hadamardMag
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hh.ne']
  constructor
  · intro h₁ hh₁ h₂ hh₂ hle
    dsimp only
    have hh1' : 0 < h₁ := Set.mem_Ioi.mp hh₁
    have hh2' : 0 < h₂ := Set.mem_Ioi.mp hh₂
    rw [hdiv_eq hh1', hdiv_eq hh2']
    refine Finset.sum_le_sum fun j _ => ?_
    have hd1 : 0 < h₁ ^ 2 + y j ^ 2 := by positivity [hy j]
    have hd2 : 0 < h₂ ^ 2 + y j ^ 2 := by positivity [hy j]
    rw [div_le_div_iff₀ hd2 hd1]
    have hsq : h₁ ^ 2 ≤ h₂ ^ 2 := by nlinarith [hh1'.le, hh2'.le]
    nlinarith
  · intro h hh
    let χ : ℝ := ∑ j : Fin m, (2 * (y j ^ 2 - h ^ 2)) / (h ^ 2 + y j ^ 2) ^ 2
    refine ⟨χ, ?_, ?_⟩
    · have hterm : ∀ j : Fin m,
          HasDerivAt (fun t : ℝ => (2 * t) / (t ^ 2 + y j ^ 2))
            ((2 * (y j ^ 2 - h ^ 2)) / (h ^ 2 + y j ^ 2) ^ 2) h := by
        intro j
        have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 h := by
          simpa using (hasDerivAt_id h).const_mul 2
        have hden : HasDerivAt (fun t : ℝ => t ^ 2 + y j ^ 2) (2 * h) h := by
          simpa using (hasDerivAt_pow 2 h).add_const (y j ^ 2)
        have hpos : h ^ 2 + y j ^ 2 ≠ 0 := by positivity [hy j]
        convert hnum.div hden hpos using 1
        ring
      have hfun : hadamardMag y = fun t : ℝ => ∑ j : Fin m, (2 * t) / (t ^ 2 + y j ^ 2) := rfl
      rw [hfun]
      exact HasDerivAt.fun_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hterm j)
    · rw [hdiv_eq hh]
      refine Finset.sum_le_sum fun j _ => ?_
      have hd : 0 < h ^ 2 + y j ^ 2 := by positivity [hy j]
      have hd2 : 0 < (h ^ 2 + y j ^ 2) ^ 2 := sq_pos_of_pos hd
      rw [div_le_div_iff₀ hd2 hd]
      nlinarith [sq_nonneg h]

def elSymm {m : ℕ} (a : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, ∏ j ∈ s, a j

theorem newman_moment_bound {m : ℕ} (a : Fin m → ℝ) (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    (k.factorial : ℝ) * elSymm a k ≤ (∑ j : Fin m, a j) ^ k := by
  induction k with
  | zero => simp [elSymm]
  | succ k ih =>
      have hstep : ((k + 1 : ℕ) : ℝ) * elSymm a (k + 1) ≤
          (∑ j : Fin m, a j) * elSymm a k := by
        have hid : ((k + 1 : ℕ) : ℝ) * elSymm a (k + 1) =
            ∑ t ∈ Finset.univ.powersetCard (k + 1),
              ∑ j ∈ t, a j * ∏ i ∈ t.erase j, a i := by
          unfold elSymm
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hcard : t.card = k + 1 := (Finset.mem_powersetCard.mp ht).2
          have hterm : ∀ j ∈ t, a j * ∏ i ∈ t.erase j, a i = ∏ i ∈ t, a i := fun j hj =>
            Finset.mul_prod_erase t a hj
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
        have hswap : (∑ t ∈ Finset.univ.powersetCard (k + 1),
              ∑ j ∈ t, a j * ∏ i ∈ t.erase j, a i) =
            ∑ j : Fin m, a j * ∑ s ∈ (Finset.univ.powersetCard k).filter (fun s => j ∉ s),
              ∏ i ∈ s, a i := by
          have hleft : (∑ t ∈ Finset.univ.powersetCard (k + 1),
                ∑ j ∈ t, a j * ∏ i ∈ t.erase j, a i) =
              ∑ p ∈ (Finset.univ.powersetCard (k + 1)).sigma (fun t => t),
                a p.2 * ∏ i ∈ p.1.erase p.2, a i := by
            exact (Finset.sum_sigma (Finset.univ.powersetCard (k + 1)) (fun t => t)
              (fun p => a p.2 * ∏ i ∈ p.1.erase p.2, a i)).symm
          have hright : (∑ j : Fin m, a j *
                ∑ s ∈ (Finset.univ.powersetCard k).filter (fun s => j ∉ s),
                  ∏ i ∈ s, a i) =
              ∑ q ∈ (Finset.univ : Finset (Fin m)).sigma
                  (fun j => (Finset.univ.powersetCard k).filter (fun s => j ∉ s)),
                a q.1 * ∏ i ∈ q.2, a i := by
            simp_rw [Finset.mul_sum]
            exact (Finset.sum_sigma Finset.univ
              (fun j => (Finset.univ.powersetCard k).filter (fun s => j ∉ s))
              (fun q => a q.1 * ∏ i ∈ q.2, a i)).symm
          rw [hleft, hright]
          refine Finset.sum_bij (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨t, j⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter,
              Finset.mem_univ, true_and] at hp ⊢
            refine ⟨⟨Finset.Subset.trans (Finset.erase_subset j t) hp.1.1, ?_⟩,
              Finset.notMem_erase j t⟩
            rw [Finset.card_erase_of_mem hp.2, hp.1.2, Nat.add_sub_cancel]
          · intro ⟨t₁, j₁⟩ hp₁ ⟨t₂, j₂⟩ hp₂ heq
            simp only [Sigma.mk.inj_iff] at heq
            rcases heq with ⟨hj, hs⟩
            subst hj
            have hs' : t₁.erase j₁ = t₂.erase j₁ := eq_of_heq hs
            simp only [Finset.mem_sigma] at hp₁ hp₂
            have ht : t₁ = t₂ := by
              rw [← Finset.insert_erase hp₁.2, ← Finset.insert_erase hp₂.2, hs']
            subst ht
            rfl
          · intro ⟨j, s⟩ hq
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
              Finset.mem_powersetCard, true_and] at hq
            refine ⟨⟨insert j s, j⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_insert,
                true_or, and_true]
              refine ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_univ j, hq.1.1⟩, ?_⟩
              rw [Finset.card_insert_of_notMem hq.2, hq.1.2]
            · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
              exact Finset.erase_insert hq.2
          · intro ⟨t, j⟩ _; rfl
        rw [hid, hswap]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (ha j)
        unfold elSymm
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun s _ _ => Finset.prod_nonneg fun i _ => ha i)
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, mul_assoc]
      calc ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℝ) * elSymm a (k + 1))
          = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * elSymm a (k + 1)) := by ring
        _ ≤ (k.factorial : ℝ) * ((∑ j : Fin m, a j) * elSymm a k) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
        _ = (∑ j : Fin m, a j) * ((k.factorial : ℝ) * elSymm a k) := by ring
        _ ≤ (∑ j : Fin m, a j) * (∑ j : Fin m, a j) ^ k :=
            mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun j _ => ha j)
        _ = (∑ j : Fin m, a j) ^ (k + 1) := (pow_succ' _ k).symm

theorem phi4_domination_ineq {n K r : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hbound : 2 * K ≤ Real.sqrt n) :
    K * r - (1 / 2 : ℝ) * K ^ 2 ≤ r ^ 2 / (1 + r / Real.sqrt n) := by
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hden_pos : 0 < 1 + r / Real.sqrt n := by positivity
  rw [le_div_iff₀ hden_pos]
  by_cases hrn : r ≤ Real.sqrt n
  · have h1 : (1 + r / Real.sqrt n) ≤ 2 := by
      have : r / Real.sqrt n ≤ 1 := (div_le_one hsn_pos).mpr hrn
      linarith
    have hnn : 0 ≤ (r - K) ^ 2 := sq_nonneg _
    by_cases hKr : K * r - (1 / 2 : ℝ) * K ^ 2 ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hKr hden_pos.le).trans (sq_nonneg r)
    · have hKr_pos : 0 < K * r - (1 / 2 : ℝ) * K ^ 2 := lt_of_not_ge hKr
      have hmul : (K * r - (1 / 2 : ℝ) * K ^ 2) * (1 + r / Real.sqrt n) ≤
          (K * r - (1 / 2 : ℝ) * K ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left h1 hKr_pos.le
      linarith
  · have hrn_gt : Real.sqrt n < r := lt_of_not_ge hrn
    have h1 : 1 + r / Real.sqrt n ≤ 2 * (r / Real.sqrt n) := by
      have : 1 ≤ r / Real.sqrt n := (one_le_div hsn_pos).mpr hrn_gt.le
      linarith
    have h2 : K * (1 + r / Real.sqrt n) ≤ 2 * (K * (r / Real.sqrt n)) := by
      have := mul_le_mul_of_nonneg_left h1 hK
      linarith
    have h3 : 2 * K * (r / Real.sqrt n) ≤ Real.sqrt n * (r / Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hbound (div_nonneg hr hsn_pos.le)
    have h4 : Real.sqrt n * (r / Real.sqrt n) = r := mul_div_cancel₀ r hsn_pos.ne'
    have hKr_le : K * (1 + r / Real.sqrt n) ≤ r := by linarith
    have hr_le : K * r * (1 + r / Real.sqrt n) ≤ r ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKr_le hr
      linarith [show K * r * (1 + r / Real.sqrt n) = K * (1 + r / Real.sqrt n) * r by ring,
        show r * r = r ^ 2 by ring]
    have hsub_nn : 0 ≤ (1 / 2 : ℝ) * K ^ 2 * (1 + r / Real.sqrt n) := by positivity
    linarith

theorem remark_7_2_counterexample (D : ℕ) (J : ℝ) (hJ : 0 < J)
    (hJbig : 2 < ((D : ℝ) - 2) * J) :
    (2 + 4 * J) ^ 2 - 4 * (1 + 2 * (D : ℝ) * J ^ 2) < 0 := by
  have heq : (2 + 4 * J) ^ 2 - 4 * (1 + 2 * (D : ℝ) * J ^ 2) =
      8 * J * (2 - ((D : ℝ) - 2) * J) := by ring
  rw [heq]
  exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hJ) (sub_neg.mpr hJbig)

theorem remark_7_3_negative_coupling_counterexample :
    ∃ z : ℝ, 0 < z ∧ (3493 / 3072 : ℝ) - (163 / 1024 : ℝ) * z ^ 2 = 0 := by
  refine ⟨Real.sqrt (3493 / 489), Real.sqrt_pos.mpr (by norm_num), ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

end AnisotropicSVDAndNewmanCumulants

section LeeYangCoalescenceLogCFTAndHubbardStratonovich

def leeYangTransfer (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z₁, 1; 0, z₂]

theorem transfer_diagonalizable_distinct {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, z₂ - z₁]
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -(z₂ - z₁)⁻¹; 0, (z₂ - z₁)⁻¹]
    Pinv * P = 1 ∧ Pinv * leeYangTransfer z₁ z₂ * P = Matrix.diagonal ![z₁, z₂] := by
  intro P Pinv
  have hsub : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hsub]
  · have hcol01 : z₁ + (1 + -((z₂ - z₁)⁻¹ * z₂)) * (z₂ - z₁) = 0 := by
      field_simp [hsub]; ring
    have hcol11 : (z₂ - z₁)⁻¹ * z₂ * (z₂ - z₁) = z₂ := by
      field_simp [hsub]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, leeYangTransfer, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hcol01
    · exact hcol11

def jordanNilpotent2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

theorem jordanNilpotent2_sq : jordanNilpotent2 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two]

theorem leeYang_coalescence_jordan_cell (zc : ℂ) :
    leeYangTransfer zc zc = zc • (1 : Matrix (Fin 2) (Fin 2) ℂ) + jordanNilpotent2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leeYangTransfer, jordanNilpotent2]

theorem jordanNilpotent2_drazin_index2 :
    jordanNilpotent2 * 0 = 0 * jordanNilpotent2 ∧
      0 * jordanNilpotent2 * 0 = 0 ∧
      jordanNilpotent2 ^ (2 + 1) * 0 = jordanNilpotent2 ^ 2 := by
  simp [jordanNilpotent2_sq]

section LogCFTExp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem logcft_unipotent_flow_eq_exp (t : ℝ) :
    NormedSpace.exp (t • jordanNilpotent2) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • jordanNilpotent2 := by
  have hnil : jordanNilpotent2 * jordanNilpotent2 = 0 := by
    rw [← sq]; exact jordanNilpotent2_sq
  have hpow2 : (t • jordanNilpotent2) ^ 2 = 0 := by
    rw [sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hnil, smul_zero, smul_zero]
  have hpow_ge : ∀ k : ℕ, (t • jordanNilpotent2) ^ (k + 2) = 0 := by
    intro k
    rw [pow_add, hpow2, mul_zero]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have hsum : Summable (fun k : ℕ => ((Nat.factorial k : ℝ)⁻¹) • ((t • jordanNilpotent2) ^ k)) := by
    have hfin : ∀ k ≥ 2, ((Nat.factorial k : ℝ)⁻¹) • ((t • jordanNilpotent2) ^ k) = 0 := by
      intro k hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm 2 r, hpow_ge r, smul_zero]
    exact summable_of_ne_finset_zero (s := {0, 1}) fun k hk => by
      have hk2 : 2 ≤ k := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        omega
      exact hfin k hk2
  rw [hsum.tsum_eq_zero_add]
  have hsum1 : Summable (fun k : ℕ =>
      ((Nat.factorial (k + 1) : ℝ)⁻¹) • ((t • jordanNilpotent2) ^ (k + 1))) :=
    (summable_nat_add_iff 1).mpr hsum
  rw [hsum1.tsum_eq_zero_add]
  have htail : (∑' k : ℕ, ((Nat.factorial (k + 2) : ℝ)⁻¹) •
      ((t • jordanNilpotent2) ^ (k + 2))) = 0 := by
    simp [hpow_ge]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    Nat.factorial_one, pow_one]
  simpa using congrArg (fun x => 1 + t • jordanNilpotent2 + x) htail

end LogCFTExp

theorem hubbard_stratonovich_rank1 {J : ℝ} (hJ : 0 < J) (S : ℝ) :
    ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J) + S * x) =
      Real.sqrt (2 * Real.pi * J) * Real.exp ((J / 2) * S ^ 2) := by
  have hcomp : ∀ x : ℝ,
      Real.exp (-(x ^ 2) / (2 * J) + S * x) =
        Real.exp ((J / 2) * S ^ 2) * Real.exp (-((x - J * S) ^ 2) / (2 * J)) := by
    intro x
    rw [← Real.exp_add]
    congr 1
    field_simp [hJ.ne']
    ring
  simp_rw [hcomp, MeasureTheory.integral_const_mul]
  have htrans : (∫ x : ℝ, Real.exp (-((x - J * S) ^ 2) / (2 * J))) =
      ∫ y : ℝ, Real.exp (-(y ^ 2) / (2 * J)) :=
    MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * J))) (J * S)
  have hgauss : (∫ y : ℝ, Real.exp (-(y ^ 2) / (2 * J))) = Real.sqrt (2 * Real.pi * J) := by
    have hfun : (fun y : ℝ => Real.exp (-(y ^ 2) / (2 * J))) =
        fun y : ℝ => Real.exp (-((2 * J)⁻¹) * y ^ 2) := by
      funext y; congr 1; ring
    rw [hfun, integral_gaussian (2 * J)⁻¹]
    have hdiv : Real.pi / (2 * J)⁻¹ = 2 * Real.pi * J := by
      rw [div_inv_eq_mul]; ring
    rw [hdiv]
  rw [htrans, hgauss, mul_comm]

theorem hopfield_hubbard_stratonovich {N : ℕ} {J : ℝ} (hJ : 0 < J) (w : Fin N → ℝ) :
    (∑ σ : Fin N → Bool, Real.exp ((J / 2) * (∑ i : Fin N, w i * spinSign (σ i)) ^ 2)) =
      (Real.sqrt (2 * Real.pi * J))⁻¹ *
        ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin N, (Real.exp (x * w i) + Real.exp (-(x * w i))) := by
  let f : (Fin N → Bool) → ℝ → ℝ := fun σ x =>
    Real.exp (-(x ^ 2) / (2 * J) + (∑ i : Fin N, w i * spinSign (σ i)) * x)
  have hint : ∀ σ : Fin N → Bool, Integrable (f σ) volume := by
    intro σ
    let S := ∑ i : Fin N, w i * spinSign (σ i)
    have hcomp : f σ = fun x =>
        Real.exp ((J / 2) * S ^ 2) * Real.exp (-((2 * J)⁻¹) * (x - J * S) ^ 2) := by
      funext x
      dsimp [f, S]
      rw [← Real.exp_add]
      congr 1
      field_simp [hJ.ne']
      ring
    rw [hcomp]
    have hb : 0 < (2 * J)⁻¹ := inv_pos.mpr (by positivity)
    exact ((integrable_exp_neg_mul_sq hb).comp_sub_right (J * S)).const_mul _
  have hsum_int :
      (∑ σ : Fin N → Bool, ∫ x : ℝ, f σ x) = ∫ x : ℝ, ∑ σ : Fin N → Bool, f σ x := by
    classical
    have hgen : ∀ s : Finset (Fin N → Bool),
        (∑ σ ∈ s, ∫ x : ℝ, f σ x) = ∫ x : ℝ, ∑ σ ∈ s, f σ x := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert σ s hσ ih =>
          rw [Finset.sum_insert hσ, ih]
          have hs_int : Integrable (fun x => ∑ τ ∈ s, f τ x) volume := by
            clear ih hσ
            induction s using Finset.induction with
            | empty => simp
            | @insert τ s' hτ ih' =>
                simp_rw [Finset.sum_insert hτ]
                exact (hint τ).add ih'
          simp_rw [Finset.sum_insert hσ]
          exact (MeasureTheory.integral_add (hint σ) hs_int).symm
    exact hgen Finset.univ
  have hHS : ∀ σ : Fin N → Bool,
      ∫ x : ℝ, f σ x =
        Real.sqrt (2 * Real.pi * J) *
          Real.exp ((J / 2) * (∑ i : Fin N, w i * spinSign (σ i)) ^ 2) := fun σ =>
    hubbard_stratonovich_rank1 hJ (∑ i : Fin N, w i * spinSign (σ i))
  have hprod_id : ∀ x : ℝ,
      (∑ σ : Fin N → Bool, f σ x) =
        Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin N, (Real.exp (x * w i) + Real.exp (-(x * w i))) := by
    intro x
    have hterm : ∀ σ : Fin N → Bool,
        f σ x = Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin N, if σ i then Real.exp (-(x * w i)) else Real.exp (x * w i) := by
      intro σ
      dsimp [f]
      rw [Real.exp_add]
      congr 1
      rw [Finset.sum_mul, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases hσ : σ i
      · simp [spinSign, mul_comm]
      · simp [spinSign, mul_comm]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hprod : (∏ i : Fin N, (Real.exp (x * w i) + Real.exp (-(x * w i)))) =
        ∏ i : Fin N, ∑ b : Bool, if b then Real.exp (-(x * w i)) else Real.exp (x * w i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp [add_comm]
    rw [hprod, Fintype.prod_sum]
  have hLHS :
      Real.sqrt (2 * Real.pi * J) *
          ∑ σ : Fin N → Bool, Real.exp ((J / 2) * (∑ i : Fin N, w i * spinSign (σ i)) ^ 2) =
        ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J)) *
          ∏ i : Fin N, (Real.exp (x * w i) + Real.exp (-(x * w i))) := by
    rw [Finset.mul_sum]
    calc ∑ σ : Fin N → Bool, Real.sqrt (2 * Real.pi * J) *
            Real.exp ((J / 2) * (∑ i : Fin N, w i * spinSign (σ i)) ^ 2)
        = ∑ σ : Fin N → Bool, ∫ x : ℝ, f σ x := by
            refine Finset.sum_congr rfl fun σ _ => (hHS σ).symm
      _ = ∫ x : ℝ, ∑ σ : Fin N → Bool, f σ x := hsum_int
      _ = ∫ x : ℝ, Real.exp (-(x ^ 2) / (2 * J)) *
            ∏ i : Fin N, (Real.exp (x * w i) + Real.exp (-(x * w i))) := by
            simp_rw [hprod_id]
  have hsqrt_ne : Real.sqrt (2 * Real.pi * J) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) hJ)).ne'
  rw [← hLHS, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]

end LeeYangCoalescenceLogCFTAndHubbardStratonovich


section NoncommutativityWitnesses

def drotorMatE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def drotorMatE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem drotorMat2C_noncomm : drotorMatE01 * drotorMatE10 ≠ drotorMatE10 * drotorMatE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [drotorMatE01, drotorMatE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

def drotorMatRE01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
def drotorMatRE10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem drotorMat2R_noncomm : drotorMatRE01 * drotorMatRE10 ≠ drotorMatRE10 * drotorMatRE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [drotorMatRE01, drotorMatRE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommutativityWitnesses

end DRotorLeeYangAndBridges
