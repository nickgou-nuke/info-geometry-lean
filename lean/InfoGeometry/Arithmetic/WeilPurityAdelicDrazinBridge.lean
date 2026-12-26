/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.NumberTheory.WeilWeightSubspaceRestriction
import InfoGeometry.Physics.AdelicDrazinKuboBerezinian
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Weil Purity–Adelic Drazin–Berezinian Bridge

Connects Weil-weight metric scaling (`Fᴴ * H * F = (q ^ w : ℂ) • H`, `H > 0`, `q > 0`)
with integral determinantal height (`primeBudget`, `detIndex`), Drazin radical
vanishing (`DrazinWitness`), and graded Berezinian superdimension scaling:

1. **Real & Complex Determinant Scaling (`scaled_metric_det_square`, `scaled_metric_norm_det_sq`)**:
   `Fᵀ * H * F = c • H` (`H.det ≠ 0`) implies `F.det ^ 2 = c ^ |n|`;
   `Fᴴ * H * F = (q ^ w : ℂ) • H` (`H.PosDef`) implies `‖F.det‖ ^ 2 = (q ^ w) ^ d`.
2. **Weil Weight Determines Adelic Synthesis Height (`integral_weil_weight_adelic_height`)**:
   For an integral matrix `A : Matrix (Fin d) (Fin d) ℤ` whose complexification satisfies
   `A_ℂᴴ * H * A_ℂ = (q ^ w : ℂ) • H`, `2 * primeBudget (detIndex A) = d * w * log q`.
3. **Weight-Zero Unimodularity (`weight_zero_integral_unimodular`)**:
   When `w = 0`, `detIndex A = 1` and `primeBudget (detIndex A) = 0`.
4. **Purity Rules Out Zero-Mode Drazin Radicals (`purity_drazin_radical_zero`)**:
   `F.det ≠ 0`, so every `DrazinWitness F` has `D.stable = 1` and `D.radical = 0`.
5. **Graded Berezinian Superdimension Scaling (`graded_weil_weight_logBer`)**:
   `log ‖F₊.det‖ - log ‖F₋.det‖ = ((d₊ : ℝ) - (d₋ : ℝ)) * (w / 2) * log q`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge

open Matrix
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
open scoped ComplexOrder

/-- Real scaled-metric determinant identity:
`Fᵀ * H * F = c • H` with `H.det ≠ 0` implies `F.det ^ 2 = c ^ Fintype.card n`. -/
theorem scaled_metric_det_square {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℝ) (c : ℝ) (hH : H.det ≠ 0)
    (hF : Fᵀ * H * F = c • H) :
    F.det ^ 2 = c ^ Fintype.card n := by
  have hd := congrArg Matrix.det hF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hd
  apply mul_right_cancel₀ hH
  calc
    F.det ^ 2 * H.det = F.det * H.det * F.det := by ring
    _ = c ^ Fintype.card n * H.det := hd

/-- Complex Hermitian scaled-metric determinant identity:
`Fᴴ * H * F = (q ^ w : ℂ) • H` with `H.PosDef` implies `‖F.det‖ ^ 2 = (q ^ w) ^ d`. -/
theorem scaled_metric_norm_det_sq {d : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    {q w : ℝ}
    (hF : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H) :
    ‖F.det‖ ^ 2 = (q ^ w) ^ d := by
  have hH_det_pos : 0 < H.det := hH.det_pos
  have hH_det_ne : H.det ≠ 0 := by
    intro h0
    rw [h0] at hH_det_pos
    exact lt_irrefl 0 hH_det_pos
  have hd := congrArg Matrix.det hF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_smul,
    Fintype.card_fin] at hd
  have hstar : star F.det * F.det = ((‖F.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.sq_norm]
  have hd' : ((‖F.det‖ ^ 2 : ℝ) : ℂ) * H.det = (((q ^ w) ^ d : ℝ) : ℂ) * H.det := by
    calc
      ((‖F.det‖ ^ 2 : ℝ) : ℂ) * H.det = star F.det * F.det * H.det := by rw [hstar]
      _ = star F.det * H.det * F.det := by ring
      _ = ((q ^ w : ℝ) : ℂ) ^ d * H.det := hd
      _ = (((q ^ w) ^ d : ℝ) : ℂ) * H.det := by push_cast; rfl
  have hC : ((‖F.det‖ ^ 2 : ℝ) : ℂ) = (((q ^ w) ^ d : ℝ) : ℂ) :=
    mul_right_cancel₀ hH_det_ne hd'
  exact Complex.ofReal_injective hC

private lemma det_complex_of_int {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    (A.map (Int.castRingHom ℂ)).det = (A.det : ℂ) :=
  ((Int.castRingHom ℂ).map_det A).symm

private lemma real_mul_assoc_two (a b c d : ℝ) (h : 2 * a = b * (c * d)) :
    2 * a = b * c * d := by
  linarith only [h]

/-- **Weil Weight Determines Adelic Synthesis Height**:
if the complexification of an integral matrix `A : Matrix (Fin d) (Fin d) ℤ` satisfies
`A_ℂᴴ * H * A_ℂ = (q ^ w : ℂ) • H` with `H.PosDef` and `0 < q`, then
`2 * primeBudget (detIndex A) = d * w * Real.log q`. -/
theorem integral_weil_weight_adelic_height {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    {q w : ℝ} (hq : 0 < q)
    (hF : (A.map (Int.castRingHom ℂ))ᴴ * H * (A.map (Int.castRingHom ℂ)) =
      ((q ^ w : ℝ) : ℂ) • H) :
    2 * primeBudget (detIndex A) = (d : ℝ) * w * Real.log q := by
  have hsq := scaled_metric_norm_det_sq (A.map (Int.castRingHom ℂ)) H hH hF
  rw [det_complex_of_int] at hsq
  have hnorm_det : ‖(A.det : ℂ)‖ = (detIndex A : ℝ) := by
    rw [Complex.norm_intCast]
    simp [detIndex]
  rw [hnorm_det] at hsq
  have hqw_pos : 0 < q ^ w := Real.rpow_pos_of_pos hq w
  have hdet_ne : detIndex A ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero, zero_pow (by norm_num)] at hsq
    exact (pow_pos hqw_pos d).ne' hsq.symm
  have hlog := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_pow, Real.log_rpow hq] at hlog
  rw [← height_primeBudget (detIndex A), height]
  exact real_mul_assoc_two _ _ _ _ (by simpa using hlog)

/-- **Weight-Zero Unimodularity**:
if an integral matrix `A` preserves a positive-definite Hermitian metric `H` (`w = 0`),
then `detIndex A = 1` and its adelic prime budget vanishes. -/
theorem weight_zero_integral_unimodular {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℤ) (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : (A.map (Int.castRingHom ℂ))ᴴ * H * (A.map (Int.castRingHom ℂ)) = H) :
    detIndex A = 1 ∧ primeBudget (detIndex A) = 0 := by
  have hscale : (A.map (Int.castRingHom ℂ))ᴴ * H * (A.map (Int.castRingHom ℂ)) =
      (((2 : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) • H := by
    simpa using hF
  have hsq := scaled_metric_norm_det_sq (A.map (Int.castRingHom ℂ)) H hH hscale
  rw [det_complex_of_int, Complex.norm_intCast] at hsq
  have hnorm_det : |(A.det : ℝ)| = (detIndex A : ℝ) := by
    simp [detIndex]
  rw [hnorm_det, Real.rpow_zero, one_pow] at hsq
  have hsq_nat : detIndex A ^ 2 = 1 := by exact_mod_cast hsq
  have h1 : detIndex A = 1 := by nlinarith
  refine ⟨h1, ?_⟩
  rw [h1, ← height_primeBudget 1, height]
  simp

/-- **Purity Rules Out Zero-Mode Drazin Radicals**:
any operator `F` satisfying `Fᴴ * H * F = (q ^ w : ℂ) • H` with `H.PosDef` and `0 < q`
is invertible (`F.det ≠ 0`), so any `DrazinWitness F` has `D.stable = 1` and `D.radical = 0`. -/
theorem purity_drazin_radical_zero {d : ℕ}
    (F H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    {q w : ℝ} (hq : 0 < q)
    (hF : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H)
    (D : DrazinWitness F) :
    D.stable = 1 ∧ D.radical = 0 := by
  have hsq := scaled_metric_norm_det_sq F H hH hF
  have hqw_pos : 0 < (q ^ w) ^ d := pow_pos (Real.rpow_pos_of_pos hq w) d
  have hdet_ne : F.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hsq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    exact hqw_pos.ne' hsq.symm
  let Finv := F⁻¹
  have hmul : Finv * F = 1 := Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hdet_ne)
  have hpow_mul : ∀ k : ℕ, Finv ^ k * F ^ k = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        Finv ^ (k + 1) * F ^ (k + 1)
            = Finv ^ k * (Finv * F) * F ^ k := by
              rw [pow_succ, pow_succ']
              simp only [Matrix.mul_assoc]
        _ = Finv ^ k * F ^ k := by rw [hmul, Matrix.mul_one]
        _ = 1 := ih
  have hst : D.stable = 1 := by
    have hp := D.power
    calc
      D.stable = 1 * D.stable := (Matrix.one_mul _).symm
      _ = (Finv ^ D.index * F ^ D.index) * D.stable := by rw [hpow_mul]
      _ = Finv ^ D.index * (F ^ D.index * D.stable) := by rw [Matrix.mul_assoc]
      _ = Finv ^ D.index * (F ^ D.index * (F * D.inverse)) := rfl
      _ = Finv ^ D.index * (F ^ (D.index + 1) * D.inverse) := by
          rw [pow_succ, Matrix.mul_assoc]
      _ = Finv ^ D.index * F ^ D.index := by rw [hp]
      _ = 1 := hpow_mul D.index
  have hrad : D.radical = 0 := by
    rw [DrazinWitness.radical, hst, sub_self]
  exact ⟨hst, hrad⟩

private lemma real_log_ber_superdim (lp lm dp dm w lq : ℝ)
    (hp : 2 * lp = dp * (w * lq)) (hm : 2 * lm = dm * (w * lq)) :
    lp - lm = (dp - dm) * (w / 2) * lq := by
  linarith only [hp, hm]

/-- **Graded Berezinian Superdimension Scaling**:
for graded operators `F₊`, `F₋` of common Weil weight `w` (`0 < q`),
`Real.log ‖F₊.det‖ - Real.log ‖F₋.det‖ = ((d₊ : ℝ) - (d₋ : ℝ)) * (w / 2) * Real.log q`. -/
theorem graded_weil_weight_logBer {d_pos d_neg : ℕ}
    (Fp Hp : Matrix (Fin d_pos) (Fin d_pos) ℂ) (hHp : Hp.PosDef)
    (Fm Hm : Matrix (Fin d_neg) (Fin d_neg) ℂ) (hHm : Hm.PosDef)
    {q w : ℝ} (hq : 0 < q)
    (hFp : Fpᴴ * Hp * Fp = ((q ^ w : ℝ) : ℂ) • Hp)
    (hFm : Fmᴴ * Hm * Fm = ((q ^ w : ℝ) : ℂ) • Hm) :
    Real.log ‖Fp.det‖ - Real.log ‖Fm.det‖ =
      ((d_pos : ℝ) - (d_neg : ℝ)) * (w / 2) * Real.log q := by
  have hsq_p := scaled_metric_norm_det_sq Fp Hp hHp hFp
  have hsq_m := scaled_metric_norm_det_sq Fm Hm hHm hFm
  have hlp := congrArg Real.log hsq_p
  have hlm := congrArg Real.log hsq_m
  rw [Real.log_pow, Real.log_pow, Real.log_rpow hq] at hlp hlm
  exact real_log_ber_superdim _ _ _ _ _ _ hlp hlm

end InfoGeometry.Arithmetic.WeilPurityAdelicDrazinBridge
