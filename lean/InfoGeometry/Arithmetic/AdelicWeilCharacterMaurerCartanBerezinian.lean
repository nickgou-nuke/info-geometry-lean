/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.AdelicFrobeniusBerezinianBridge
import InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge

/-!
# Adelic Weil Character - Maurer-Cartan - Modular Berezinian Anomaly Correspondence

Unifies the logarithmic determinant character across Weil purity, adelic Smith
valuations, Maurer-Cartan connections, graded modular supertraces, and Pin
superdimension multipliers:

- `weilWeight_logDet_eq`
- `weilWeight_adelicHeight_eq`
- `graded_weilWeight_logBerezinian_eq`
- `adelic_superdimension_valuation_formula`
- `logBerezinian_deriv_eq_maurerCartan_supertrace`
- `modular_supertrace_eq_logBerezinian`
- `superdimension_pin_multiplier`
- `balanced_grading_central_anomaly_cancellation`
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.AdelicWeilCharacterMaurerCartanBerezinian

open Matrix Filter
open InfoGeometry.Canonical
open InfoGeometry.Canonical.AdelicSmithBKMBerezinianLoss
open InfoGeometry.Canonical.SouriauWeylEntropodynamics
open InfoGeometry.Arithmetic.ArtinSatakeWeilWeightAdelicDrazinBridge
open InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge
open scoped BigOperators ComplexOrder _root_.Topology Matrix.Norms.L2Operator

/-- 1. Logarithmic determinant character of a Weil-weight pure Frobenius operator. -/
theorem weilWeight_logDet_eq {n : Type*} [Fintype n] [DecidableEq n]
    (F H : Matrix n n ℂ) (hH : H.PosDef) (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hF : Fᴴ * H * F = ((q ^ w : ℝ) : ℂ) • H) :
    Real.log ‖F.det‖ = ((Fintype.card n : ℝ) * w / 2) * Real.log q := by
  rw [weilWeight_det_norm F H hH q hq w hF, Real.log_rpow hq]

/-- 2. Adelic Smith height of an integral Weil-weight pure operator. -/
theorem weilWeight_adelicHeight_eq {d : ℕ}
    (F_Z : Matrix (Fin d) (Fin d) ℤ) (hS : SmithDecomposition F_Z)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hF : (F_Z.map (Int.castRingHom ℂ))ᴴ * H * (F_Z.map (Int.castRingHom ℂ)) =
      ((q ^ w : ℝ) : ℂ) • H) :
    Real.log (∏ i : Fin d, ((hS.d i).natAbs : ℝ)) = ((d : ℝ) * w / 2) * Real.log q :=
  integral_weil_log_smith_prod F_Z hS H hH q hq w hF

/-- 3. Graded logarithmic Berezinian scaling law for common Weil weight `w`. -/
theorem graded_weilWeight_logBerezinian_eq {n_pos n_neg : ℕ}
    (F_pos H_pos : Matrix (Fin n_pos) (Fin n_pos) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg H_neg : Matrix (Fin n_neg) (Fin n_neg) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hs_pos : F_posᴴ * H_pos * F_pos = ((q ^ w : ℝ) : ℂ) • H_pos)
    (hs_neg : F_negᴴ * H_neg * F_neg = ((q ^ w : ℝ) : ℂ) • H_neg) :
    Real.log ‖F_pos.det / F_neg.det‖ = (((n_pos : ℝ) - n_neg) * w / 2) * Real.log q :=
  graded_weil_berezinian_log F_pos H_pos hH_pos F_neg H_neg hH_neg q hq w hs_pos hs_neg

/-- 4. Adelic superdimension valuation formula for graded integral operators. -/
theorem adelic_superdimension_valuation_formula {n_pos n_neg : ℕ}
    (F_pos_Z : Matrix (Fin n_pos) (Fin n_pos) ℤ) (hS_pos : SmithDecomposition F_pos_Z)
    (H_pos : Matrix (Fin n_pos) (Fin n_pos) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg_Z : Matrix (Fin n_neg) (Fin n_neg) ℤ) (hS_neg : SmithDecomposition F_neg_Z)
    (H_neg : Matrix (Fin n_neg) (Fin n_neg) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hs_pos : (F_pos_Z.map (Int.castRingHom ℂ))ᴴ * H_pos *
        (F_pos_Z.map (Int.castRingHom ℂ)) = ((q ^ w : ℝ) : ℂ) • H_pos)
    (hs_neg : (F_neg_Z.map (Int.castRingHom ℂ))ᴴ * H_neg *
        (F_neg_Z.map (Int.castRingHom ℂ)) = ((q ^ w : ℝ) : ℂ) • H_neg) :
    Real.log (∏ i : Fin n_pos, ((hS_pos.d i).natAbs : ℝ)) -
        Real.log (∏ j : Fin n_neg, ((hS_neg.d j).natAbs : ℝ)) =
      (((n_pos : ℝ) - n_neg) * w / 2) * Real.log q := by
  rw [integral_weil_log_smith_prod F_pos_Z hS_pos H_pos hH_pos q hq w hs_pos,
    integral_weil_log_smith_prod F_neg_Z hS_neg H_neg hH_neg q hq w hs_neg,
    ← sub_mul, ← sub_div, ← sub_mul]

/-- 5. Maurer-Cartan supertrace formula: `d/dt log |Ber(F(t))| = Re(Str(F(t)⁻¹ F'(t)))`. -/
theorem logBerezinian_deriv_eq_maurerCartan_supertrace
    {n_pos n_neg : Type*} [Fintype n_pos] [DecidableEq n_pos]
    [Fintype n_neg] [DecidableEq n_neg]
    {F_pos : ℝ → Matrix n_pos n_pos ℂ} {F'_pos : Matrix n_pos n_pos ℂ}
    {F_neg : ℝ → Matrix n_neg n_neg ℂ} {F'_neg : Matrix n_neg n_neg ℂ}
    {t : ℝ}
    (hF_pos : HasDerivAt F_pos F'_pos t) (hU_pos : IsUnit (F_pos t))
    (hF_neg : HasDerivAt F_neg F'_neg t) (hU_neg : IsUnit (F_neg t)) :
    HasDerivAt (fun s => Real.log ‖(F_pos s).det / (F_neg s).det‖)
      ((Matrix.trace ((F_pos t)⁻¹ * F'_pos)).re -
        (Matrix.trace ((F_neg t)⁻¹ * F'_neg)).re) t := by
  have hd_pos := hasDerivAt_log_norm_det_eq_re_trace hF_pos hU_pos
  have hd_neg := hasDerivAt_log_norm_det_eq_re_trace hF_neg hU_neg
  have hdiff := hd_pos.sub hd_neg
  have hdet_pos_ne : (F_pos t).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (F_pos t)).mp hU_pos |>.ne_zero
  have hdet_neg_ne : (F_neg t).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det (F_neg t)).mp hU_neg |>.ne_zero
  have hcont_pos : ContinuousAt (fun s => (F_pos s).det) t := by
    have hEntries (i j : n_pos) : HasDerivAt (fun s => F_pos s i j) (F'_pos i j) t :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hF_pos
    exact (InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hEntries hU_pos).continuousAt
  have hcont_neg : ContinuousAt (fun s => (F_neg s).det) t := by
    have hEntries (i j : n_neg) : HasDerivAt (fun s => F_neg s i j) (F'_neg i j) t :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hF_neg
    exact (InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hEntries hU_neg).continuousAt
  have hev : (fun s => Real.log ‖(F_pos s).det / (F_neg s).det‖) =ᶠ[𝓝 t]
      (fun s => Real.log ‖(F_pos s).det‖ - Real.log ‖(F_neg s).det‖) := by
    filter_upwards [hcont_pos.eventually_ne hdet_pos_ne,
      hcont_neg.eventually_ne hdet_neg_ne] with s hs_pos hs_neg
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hs_pos) (norm_ne_zero_iff.mpr hs_neg)]
  exact hdiff.congr_of_eventuallyEq hev

/-- 6. Thermodynamic modular supertrace: `log(Ber(exp(-K))) = -Str(K)`. -/
theorem modular_supertrace_eq_logBerezinian {n_pos n_neg : ℕ}
    (K_pos : Matrix (Fin n_pos) (Fin n_pos) ℝ)
    (K_neg : Matrix (Fin n_neg) (Fin n_neg) ℝ)
    (hdet_pos : (NormedSpace.exp (-K_pos)).det = Real.exp (Matrix.trace (-K_pos)))
    (hdet_neg : (NormedSpace.exp (-K_neg)).det = Real.exp (Matrix.trace (-K_neg))) :
    Real.log (gradedGibbsBerezinian 1 K_pos K_neg) =
      -(K_pos.trace - K_neg.trace) := by
  unfold gradedGibbsBerezinian
  rw [neg_one_smul, neg_one_smul, hdet_pos, hdet_neg,
    Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Matrix.trace_neg, Matrix.trace_neg,
    neg_sub_neg, neg_sub]

/-- 7. Central Pin multiplier controlled by the superdimension `n_pos - n_neg`. -/
theorem superdimension_pin_multiplier (n_pos n_neg : ℕ) :
    (-1 : Matrix (Fin n_pos) (Fin n_pos) ℂ).det /
        (-1 : Matrix (Fin n_neg) (Fin n_neg) ℂ).det =
      (-1 : ℂ) ^ n_pos / (-1 : ℂ) ^ n_neg :=
  central_pin_det_sign n_pos n_neg

/-- 8. Balanced grading (`n_pos = n_neg`) cancels both the central Weil volume scaling
    and the central binary Pin multiplier. -/
theorem balanced_grading_central_anomaly_cancellation {d : ℕ}
    (F_pos H_pos : Matrix (Fin d) (Fin d) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg H_neg : Matrix (Fin d) (Fin d) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hs_pos : F_posᴴ * H_pos * F_pos = ((q ^ w : ℝ) : ℂ) • H_pos)
    (hs_neg : F_negᴴ * H_neg * F_neg = ((q ^ w : ℝ) : ℂ) • H_neg) :
    Real.log ‖F_pos.det / F_neg.det‖ = 0 ∧
      (-1 : Matrix (Fin d) (Fin d) ℂ).det / (-1 : Matrix (Fin d) (Fin d) ℂ).det = 1 := by
  refine ⟨?_, ?_⟩
  · rw [graded_weil_berezinian_log F_pos H_pos hH_pos F_neg H_neg hH_neg q hq w hs_pos hs_neg,
      sub_self, zero_mul, zero_div, zero_mul]
  · rw [central_pin_det_sign, div_self (pow_ne_zero d (by norm_num))]

/-- 9. Weighted Euler characteristic `χ_w(V) = n_+ w_+ - n_- w_-` for independent sector
    Weil weights `w_+` and `w_-`. -/
def weightedEulerChar (n_pos n_neg : ℕ) (w_pos w_neg : ℝ) : ℝ :=
  (n_pos : ℝ) * w_pos - (n_neg : ℝ) * w_neg

/-- 10. Independent-weight graded Berezinian law:
    `log ‖det F_+ / det F_-‖ = χ_w(V) * log q / 2`. Equal dimensions alone do not cancel
    the conformal anomaly when `w_+ ≠ w_-`. -/
theorem graded_independent_weights_logBerezinian_eq {n_pos n_neg : ℕ}
    (F_pos H_pos : Matrix (Fin n_pos) (Fin n_pos) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg H_neg : Matrix (Fin n_neg) (Fin n_neg) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w_pos w_neg : ℝ)
    (hs_pos : F_posᴴ * H_pos * F_pos = ((q ^ w_pos : ℝ) : ℂ) • H_pos)
    (hs_neg : F_negᴴ * H_neg * F_neg = ((q ^ w_neg : ℝ) : ℂ) • H_neg) :
    Real.log ‖F_pos.det / F_neg.det‖ =
      weightedEulerChar n_pos n_neg w_pos w_neg * Real.log q / 2 := by
  have hpos := weilWeight_logDet_eq F_pos H_pos hH_pos q hq w_pos hs_pos
  have hneg := weilWeight_logDet_eq F_neg H_neg hH_neg q hq w_neg hs_neg
  have hdet_pos : F_pos.det ≠ 0 := by
    intro hz
    have hp := hH_pos.det_pos
    have hmul : (F_posᴴ * H_pos * F_pos).det = 0 := by
      simp [Matrix.det_mul, hz]
    rw [hs_pos, Matrix.det_smul, Fintype.card_fin] at hmul
    have hqw : (((q ^ w_pos : ℝ) : ℂ) ^ n_pos) ≠ 0 :=
      pow_ne_zero n_pos (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq w_pos).ne')
    have hHd : H_pos.det = 0 := (mul_eq_zero.mp hmul).resolve_left hqw
    rw [hHd] at hp
    exact lt_irrefl 0 hp
  have hdet_neg : F_neg.det ≠ 0 := by
    intro hz
    have hp := hH_neg.det_pos
    have hmul : (F_negᴴ * H_neg * F_neg).det = 0 := by
      simp [Matrix.det_mul, hz]
    rw [hs_neg, Matrix.det_smul, Fintype.card_fin] at hmul
    have hqw : (((q ^ w_neg : ℝ) : ℂ) ^ n_neg) ≠ 0 :=
      pow_ne_zero n_neg (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq w_neg).ne')
    have hHd : H_neg.det = 0 := (mul_eq_zero.mp hmul).resolve_left hqw
    rw [hHd] at hp
    exact lt_irrefl 0 hp
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hdet_pos) (norm_ne_zero_iff.mpr hdet_neg),
    hpos, hneg]
  simp only [Fintype.card_fin]
  unfold weightedEulerChar
  rw [← sub_mul, ← sub_div, div_mul_eq_mul_div]

section Witness

/-- Concrete integral Frobenius witness at `q = 4 = 2²`, `w = 1`: `F = 2` on `Fin 1`. -/
def witnessF : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => 2

/-- Identity Hermitian metric `H = 1` on `Fin 1`. -/
def witnessH : Matrix (Fin 1) (Fin 1) ℂ := 1

theorem witness_pure :
    witnessFᴴ * witnessH * witnessF = (((4 : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) • witnessH := by
  ext i j
  fin_cases i
  fin_cases j
  simp [witnessF, witnessH, Matrix.mul_apply, Matrix.conjTranspose_apply]
  norm_num

theorem witness_det : witnessF.det = 2 := by
  simp [witnessF]

theorem witness_balanced :
    Real.log ‖witnessF.det / witnessF.det‖ = 0 ∧
      ((-1 : Matrix (Fin 1) (Fin 1) ℂ).det /
        (-1 : Matrix (Fin 1) (Fin 1) ℂ).det) = 1 :=
  balanced_grading_central_anomaly_cancellation
    witnessF witnessH Matrix.PosDef.one
    witnessF witnessH Matrix.PosDef.one
    4 (by norm_num) 1 witness_pure witness_pure

/-- Nonzero single-grade arithmetic height `log 2 = (1 * 1 / 2) * log 4`, even though
    the paired graded Berezinian height cancels. -/
theorem witness_adelic_height :
    ∑ pr ∈ ({2} : Finset ℕ), ((2 : ℕ).factorization pr : ℝ) * Real.log (pr : ℝ) =
      ((1 : ℕ) : ℝ) * 1 * Real.log 4 / 2 := by
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Finset.sum_singleton, Nat.prime_two.factorization_self, Nat.cast_one, one_mul, h2]
  norm_num

end Witness

end InfoGeometry.Arithmetic.AdelicWeilCharacterMaurerCartanBerezinian
