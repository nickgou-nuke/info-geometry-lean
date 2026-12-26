/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GaloisInvariantSpectralMetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.FiveGeneralizationsSynthesis

open Matrix
open scoped ComplexOrder

theorem five_gen_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [A, B] at h01

section Pillar1_GaloisDistributionalHessian

def hinge (n x : ℝ) : ℝ :=
  max (x - n) 0

theorem convexOn_hinge (n : ℝ) : ConvexOn ℝ Set.univ (hinge n) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [hinge, smul_eq_mul]
  have hlin : a * x + b * y - n = a * (x - n) + b * (y - n) := by
    calc a * x + b * y - n = a * x + b * y - (a + b) * n := by rw [hab, one_mul]
      _ = a * (x - n) + b * (y - n) := by ring
  rw [hlin]
  refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)

def galoisProjectedPrimitive {G : Type*} [Group G] [Fintype G] {d N : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (u : Fin d → ℂ) (w : Fin N → ℝ) (loc : Fin N → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin N, w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
    hinge (loc k) x

theorem convexOn_galoisProjectedPrimitive {G : Type*} [Group G] [Fintype G] {d N : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (u : Fin d → ℂ) (w : Fin N → ℝ) (hw : ∀ k, 0 ≤ w k) (loc : Fin N → ℝ) :
    ConvexOn ℝ Set.univ (galoisProjectedPrimitive ρ u w loc) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  unfold galoisProjectedPrimitive
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have hH := (GaloisInvariantSpectralMetric.weylGaloisMetric_posDef_and_invariant ρ).1
  have hquad_nn : 0 ≤ (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re := by
    by_cases hu : u = 0
    · subst hu; simp
    · exact (hH.re_dotProduct_pos hu).le
  have hc : 0 ≤ w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re :=
    mul_nonneg (hw k) hquad_nn
  have hconv := (convexOn_hinge (loc k)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hc
  have hlhs : w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
      hinge (loc k) (a * x + b * y) ≤
      w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
        (a * hinge (loc k) x + b * hinge (loc k) y) := hmul
  calc w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
        hinge (loc k) (a * x + b * y)
      ≤ w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
          (a * hinge (loc k) x + b * hinge (loc k) y) := hlhs
    _ = a * (w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
          hinge (loc k) x) +
        b * (w k * (star u ⬝ᵥ (GaloisInvariantSpectralMetric.weylGaloisMetric ρ *ᵥ u)).re *
          hinge (loc k) y) := by simp only [mul_add]; linear_combination

end Pillar1_GaloisDistributionalHessian

section Pillar2_UmegakiRelativeEntropyAndAmariVariations

def umegakiTerm (a b : ℝ) : ℝ :=
  a * (Real.log a - Real.log b) - a + b

theorem umegakiTerm_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ umegakiTerm a b := by
  unfold umegakiTerm
  have hlog : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog ha.le
  have hba : a * (b / a - 1) = b - a := by field_simp [ha.ne']
  rw [hba] at hmul
  linarith

theorem umegakiTerm_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    umegakiTerm a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold umegakiTerm at h
    have hlog : Real.log (b / a) = b / a - 1 := by
      rw [Real.log_div hb.ne' ha.ne']
      have h1 : a * (Real.log b - Real.log a) = b - a := by linarith
      have h2 : a * (b / a - 1) = b - a := by field_simp [ha.ne']
      exact mul_left_cancel₀ ha.ne' (h1.trans h2.symm)
    have hba1 : b / a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hb ha) hne
      linarith
    exact (eq_of_div_eq_one hba1).symm
  · intro h
    subst h
    unfold umegakiTerm
    ring

theorem umegaki_kuboMori_amari_variations {d : ℝ} (hd : 0 < d) (h : ℝ) :
    let f : ℝ → ℝ := fun t => d * (Real.log d - Real.log (d + t * h)) - d + (d + t * h)
    let f1 : ℝ → ℝ := fun t => h - d * h / (d + t * h)
    let f2 : ℝ → ℝ := fun t => d * h ^ 2 / (d + t * h) ^ 2
    HasDerivAt f (f1 0) 0 ∧
      HasDerivAt f1 (f2 0) 0 ∧
      HasDerivAt f2 (-2 * d * h ^ 3 / d ^ 3) 0 ∧
      f1 0 = 0 ∧
      f2 0 = h ^ 2 / d := by
  intro f f1 f2
  have hl0 : d + (0 : ℝ) * h ≠ 0 := by simpa using hd.ne'
  have had : ∀ t : ℝ, HasDerivAt (fun x : ℝ => d + x * h) h t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const h).const_add d
  have hf_deriv : HasDerivAt f (f1 0) 0 := by
    have hlog := (had 0).log hl0
    have h1 := ((hasDerivAt_const (0 : ℝ) (Real.log d)).sub hlog).const_mul d
    have h2 := (h1.sub_const d).add (had 0)
    convert h2 using 1
    dsimp [f1]
    field_simp [hl0]
    ring
  have hf1_deriv : HasDerivAt f1 (f2 0) 0 := by
    have hdiv := (hasDerivAt_const (0 : ℝ) (d * h)).div (had 0) hl0
    have hsub := (hasDerivAt_const (0 : ℝ) h).sub hdiv
    convert hsub using 1
    dsimp [f2]
    field_simp [hl0]
    ring
  have hf2_deriv : HasDerivAt f2 (-2 * d * h ^ 3 / d ^ 3) 0 := by
    have hsq : HasDerivAt (fun x : ℝ => (d + x * h) ^ 2) (2 * (d + 0 * h) * h) 0 := by
      have hp := (had 0).pow 2
      convert hp using 1
      ring
    have hdiv := (hasDerivAt_const (0 : ℝ) (d * h ^ 2)).div hsq (pow_ne_zero 2 hl0)
    convert hdiv using 1
    simp only [zero_mul, add_zero]
    field_simp [hd.ne']
    ring
  have hf10 : f1 0 = 0 := by
    dsimp [f1]
    simp only [zero_mul, add_zero]
    field_simp [hd.ne']
    ring
  have hf20 : f2 0 = h ^ 2 / d := by
    dsimp [f2]
    simp only [zero_mul, add_zero]
    field_simp [hd.ne']
  exact ⟨hf_deriv, hf1_deriv, hf2_deriv, hf10, hf20⟩

end Pillar2_UmegakiRelativeEntropyAndAmariVariations

section Pillar3_WeilConvolutionPositivity

def multConvolutionAtOne {m : ℕ} (f : Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, f i * star (f i)

theorem multConvolutionAtOne_nonneg {m : ℕ} (f : Fin m → ℂ) :
    0 ≤ (multConvolutionAtOne f).re := by
  unfold multConvolutionAtOne
  simp only [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

theorem weil_gram_convolution_nonneg {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ)
    (hK : K.PosSemidef) (f : Fin m → ℂ) :
    0 ≤ (star f ⬝ᵥ (K *ᵥ f)).re := by
  simpa [RCLike.re_to_complex] using hK.re_dotProduct_nonneg f

end Pillar3_WeilConvolutionPositivity

section Pillar4_FredholmDet2AndSpectralZeta

def det2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (1 + M).det * Complex.exp (-M.trace)

private theorem hasDerivAt_det_one_add_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun w : ℂ => (1 + w • M).det) M.trace 0 := by
  have hdet : (fun w : ℂ => (1 + w • M).det) =
      fun w : ℂ => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, (1 + w • M) (σ i) i := by
    ext w
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
  rw [hdet]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt
        (fun w : ℂ => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, (1 + w • M) (σ i) i)
        (if σ = 1 then M.trace else 0) 0 := by
    intro σ
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, Equiv.Perm.sign_one]
      simp only [Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      have hfactor : ∀ i : Fin n,
          HasDerivAt (fun w : ℂ => (1 + w • M) i i) (M i i) 0 := by
        intro i
        have hfun : (fun w : ℂ => (1 + w • M) i i) = fun w : ℂ => 1 + w * M i i := by
          ext w; simp
        rw [hfun]
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (M i i)).const_add (1 : ℂ)
      have hprod := HasDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
        (fun i _ => hfactor i)
      convert hprod using 1
      · ext w; simp [Finset.prod_apply]
      · simp [Matrix.trace, Matrix.diag]
    · simp only [hσ, ↓reduceIte]
      have hmove : ∃ i j : Fin n, i ≠ j ∧ σ i ≠ i ∧ σ j ≠ j := by
        by_contra hnone
        push Not at hnone
        obtain ⟨i, hi⟩ : ∃ i : Fin n, σ i ≠ i := by
          by_contra hall
          push Not at hall
          exact hσ (Equiv.Perm.ext hall)
        have hfix : ∀ j : Fin n, j ≠ i → σ j = j := fun j hji => by
          by_contra hne
          exact hne (hnone i j hji.symm hi)
        have hinj : σ (σ i) = σ i := hfix (σ i) hi
        exact hi (σ.injective hinj)
      obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := hmove
      have hprod_zero : ∀ w : ℂ,
          (∏ i : Fin n, (1 + w • M) (σ i) i) =
            w ^ 2 * ((M (σ i₀) i₀ * M (σ j₀) j₀) *
              ∏ i ∈ (Finset.univ.erase i₀).erase j₀, (1 + w • M) (σ i) i) := by
        intro w
        have hi_mem : i₀ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i₀
        have hj_mem : j₀ ∈ (Finset.univ : Finset (Fin n)).erase i₀ :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j₀⟩
        rw [← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
        have h1 : (1 + w • M) (σ i₀) i₀ = w * M (σ i₀) i₀ := by
          simp [hi₀]
        have h2 : (1 + w • M) (σ j₀) j₀ = w * M (σ j₀) j₀ := by
          simp [hj₀]
        rw [h1, h2]
        ring
      have hg : HasDerivAt
          (fun w : ℂ => w ^ 2 * ((M (σ i₀) i₀ * M (σ j₀) j₀) *
            ∏ i ∈ (Finset.univ.erase i₀).erase j₀, (1 + w • M) (σ i) i)) 0 0 := by
        have hw2 : HasDerivAt (fun w : ℂ => w ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℂ)
        have hrest : ∃ c : ℂ, HasDerivAt
            (fun w : ℂ => (M (σ i₀) i₀ * M (σ j₀) j₀) *
              ∏ i ∈ (Finset.univ.erase i₀).erase j₀, (1 + w • M) (σ i) i) c 0 := by
          suffices hs : ∀ s : Finset (Fin n), ∃ c : ℂ,
              HasDerivAt (fun w : ℂ => ∏ i ∈ s, (1 + w • M) (σ i) i) c 0 by
            obtain ⟨c, hc⟩ := hs ((Finset.univ.erase i₀).erase j₀)
            exact ⟨_, hc.const_mul _⟩
          intro s
          induction s using Finset.induction_on with
          | empty => exact ⟨0, by simpa using hasDerivAt_const (0 : ℂ) (1 : ℂ)⟩
          | @insert a s ha ih =>
            obtain ⟨cs, hcs⟩ := ih
            have ha_d : HasDerivAt (fun w : ℂ => (1 + w • M) (σ a) a) (M (σ a) a) 0 := by
              have hfun : (fun w : ℂ => (1 + w • M) (σ a) a) =
                  fun w : ℂ => (1 : Matrix (Fin n) (Fin n) ℂ) (σ a) a + w * M (σ a) a := by
                ext w; simp
              rw [hfun]
              exact ((hasDerivAt_const (0 : ℂ) _).add
                ((hasDerivAt_id (0 : ℂ)).mul_const _)).congr_deriv (by simp)
            refine ⟨M (σ a) a * (∏ i ∈ s, (1 + (0 : ℂ) • M) (σ i) i) +
              (1 + (0 : ℂ) • M) (σ a) a * cs, ?_⟩
            have hmul_s := ha_d.mul hcs
            convert hmul_s using 1
            ext w; exact Finset.prod_insert ha
        obtain ⟨c, hrest'⟩ := hrest
        have hmul := hw2.mul hrest'
        exact hmul.congr_deriv (by ring)
      have hconst := hg.const_mul (Equiv.Perm.sign σ : ℂ)
      convert hconst using 1
      · ext w; rw [hprod_zero w]
      · simp
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (fun σ _ => hterm σ)
  convert hsum using 1
  · ext w; simp [Finset.sum_apply]
  · simp

theorem hasDerivAt_det2_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun w : ℂ => det2 (w • M)) 0 0 := by
  have hdet := hasDerivAt_det_one_add_smul M
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-(w • M).trace)) (-M.trace) 0 := by
    have htr : HasDerivAt (fun w : ℂ => -(w • M).trace) (-M.trace) 0 := by
      have hfun : (fun w : ℂ => -(w • M).trace) = fun w : ℂ => w * (-M.trace) := by
        ext w; rw [Matrix.trace_smul, smul_eq_mul]; ring
      rw [hfun]
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (-M.trace)
    simpa using htr.cexp
  have hmul := hdet.mul hexp
  convert hmul using 1
  · ext w; rfl
  · simp [Matrix.det_one, Matrix.trace_zero]

def spectralZeta {n : ℕ} (lam : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin n, (lam i) ^ (-s)

theorem hasDerivAt_spectralZeta_zero {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 < lam i) :
    HasDerivAt (spectralZeta lam) (-∑ i : Fin n, Real.log (lam i)) 0 ∧
      -(-∑ i : Fin n, Real.log (lam i)) = Real.log (∏ i : Fin n, lam i) := by
  have hterm : ∀ i : Fin n, HasDerivAt (fun s : ℝ => (lam i) ^ (-s)) (-Real.log (lam i)) 0 := by
    intro i
    have hl : HasDerivAt (fun s : ℝ => -s * Real.log (lam i)) (-Real.log (lam i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const (Real.log (lam i))
    have he := hl.exp
    have hfun : (fun s : ℝ => Real.exp (-s * Real.log (lam i))) = fun s => (lam i) ^ (-s) :=
      funext fun s => by rw [Real.rpow_def_of_pos (hlam i)]; congr 1; ring
    rw [hfun] at he
    simpa using he
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) (fun i _ => hterm i)
  refine ⟨?_, ?_⟩
  · convert hsum using 1
    · ext s; simp [spectralZeta]
    · rw [Finset.sum_neg_distrib]
  · rw [neg_neg, Real.log_prod (fun i _ => (hlam i).ne')]

end Pillar4_FredholmDet2AndSpectralZeta

section Pillar5_CliffordPQAndPinAnomaly

structure CliffordPQ (p q n : ℕ) where
  γ : Fin (p + q) → Matrix (Fin n) (Fin n) ℝ
  sq_pos : ∀ i : Fin (p + q), (i : ℕ) < p → γ i * γ i = 1
  sq_neg : ∀ i : Fin (p + q), p ≤ (i : ℕ) → γ i * γ i = -1
  anticomm : ∀ i j : Fin (p + q), i ≠ j → γ i * γ j = -(γ j * γ i)

def pinAnomalyClass (nPlus nMinus : ℕ) (cPlus cMinus : ZMod 2) : ZMod 2 :=
  (nPlus : ZMod 2) * cPlus - (nMinus : ZMod 2) * cMinus

theorem pinAnomaly_vanishes_iff_balanced (nPlus nMinus : ℕ) (cPlus cMinus : ZMod 2) :
    pinAnomalyClass nPlus nMinus cPlus cMinus = 0 ↔
      (nPlus : ZMod 2) * cPlus = (nMinus : ZMod 2) * cMinus :=
  sub_eq_zero

theorem pinAnomaly_equal_parity_cancels (nPlus nMinus : ℕ) (c : ZMod 2)
    (hpar : nPlus % 2 = nMinus % 2) :
    pinAnomalyClass nPlus nMinus c c = 0 := by
  rw [pinAnomaly_vanishes_iff_balanced]
  have hmod : (nPlus : ZMod 2) = (nMinus : ZMod 2) := by
    rw [← ZMod.natCast_mod nPlus 2, ← ZMod.natCast_mod nMinus 2, hpar]
  rw [hmod]

end Pillar5_CliffordPQAndPinAnomaly

end InfoGeometry.Canonical.FiveGeneralizationsSynthesis
