/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ArtinSatakeWeilWeightAdelicDrazinBridge
import InfoGeometry.Physics.ChiralHodgeWeylBerezinianBridge

/-!
# Adelic-Frobenius-Berezinian Scaling Bridge

Formalizes the Arithmetic-Adelic-Berezinian triad connecting:
1. **Logarithmic Weil Weight Character** `weilWeightChar q α = 2 * Real.log ‖α‖ / Real.log q`:
   - `weilWeightChar_mul`: additivity `w_q(α₁ * α₂) = w_q(α₁) + w_q(α₂)`
   - `weilWeightChar_inv`: negation `w_q(α⁻¹) = -w_q(α)`
   - `weilWeightChar_eq_iff_isPureOfWeight`: `w_q(α) = w ↔ IsPureOfWeight w q α`
   - `weilWeightChar_critical_line_iff`: `w_p(p^(-s)) = 1 ↔ s.re = 1 / 2`
2. **Graded Frobenius Berezinian Weight Formula**:
   - `graded_frobenius_berezinian_weight_formula`:
     `log ‖det(diag α) / det(diag β)‖ = (log q / 2) * (∑ i, w_q(α i) - ∑ j, w_q(β j))`
3. **Weyl-Berezinian Conformal Anomaly Link**:
   - `frobenius_weyl_berezinian_correspondence`: pairs `graded_weil_berezinian_log`
     with `ChiralHodgeWeylBerezinianBridge.chiralHodge_weyl_berezinian_conformal_anomaly`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.AdelicFrobeniusBerezinianBridge

open Matrix
open InfoGeometry.Arithmetic.ElladicDeligneWeightsWeakLefschetzBridge
open InfoGeometry.Arithmetic.ArtinSatakeWeilWeightAdelicDrazinBridge
open InfoGeometry.Canonical InfoGeometry.Canonical.SouriauWeylEntropodynamics
open InfoGeometry.Physics
open InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge
open scoped BigOperators ComplexOrder

/-! ## 1. Logarithmic Weil Weight Character -/

/-- Logarithmic Weil weight character `w_q(α) = 2 * log ‖α‖ / log q`. -/
def weilWeightChar (q : ℝ) (α : ℂ) : ℝ :=
  2 * Real.log ‖α‖ / Real.log q

theorem weilWeightChar_mul (q : ℝ) {α₁ α₂ : ℂ} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) :
    weilWeightChar q (α₁ * α₂) = weilWeightChar q α₁ + weilWeightChar q α₂ := by
  unfold weilWeightChar
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₁) (norm_ne_zero_iff.mpr h₂)]
  ring

theorem weilWeightChar_inv (q : ℝ) {α : ℂ} :
    weilWeightChar q α⁻¹ = -weilWeightChar q α := by
  unfold weilWeightChar
  rw [norm_inv, Real.log_inv]
  ring

theorem weilWeightChar_eq_iff_isPureOfWeight {q w : ℝ} (hq : 1 < q)
    {α : ℂ} (hα : α ≠ 0) :
    weilWeightChar q α = w ↔ IsPureOfWeight w q α := by
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  unfold weilWeightChar IsPureOfWeight
  rw [div_eq_iff hlogq_pos.ne']
  constructor
  · intro h
    have hlog : Real.log ‖α‖ = (w / 2) * Real.log q := by linarith
    rw [← Real.log_rpow hq_pos] at hlog
    exact Real.log_injOn_pos hnorm_pos (Real.rpow_pos_of_pos hq_pos _) hlog
  · intro h
    rw [h, Real.log_rpow hq_pos]
    ring

/-- Critical-line characterization: for `1 < p`, `w_p(p^(-s)) = -1 ↔ s.re = 1 / 2`. -/
theorem weilWeightChar_critical_line_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    weilWeightChar p ((p : ℂ) ^ (-s)) = -1 ↔ s.re = 1 / 2 := by
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = p ^ (-s.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  unfold weilWeightChar
  rw [hnorm, Real.log_rpow hp_pos, div_eq_iff hlogp_pos.ne']
  constructor
  · intro h
    have h' : (2 * -s.re + 1) * Real.log p = 0 := by linarith
    have h0 := (mul_eq_zero.mp h').resolve_right hlogp_pos.ne'
    linarith
  · intro h
    rw [h]
    ring

/-! ## 2. Graded Frobenius Berezinian Weight Formula -/

/-- Graded Frobenius Berezinian weight formula for diagonal Frobenius actions
    with nonzero eigenvalues `α : Fin n_pos → ℂ` and `β : Fin n_neg → ℂ`. -/
theorem graded_frobenius_berezinian_weight_formula {n_pos n_neg : ℕ}
    (q : ℝ) (hq : 0 < q) (hq1 : q ≠ 1)
    (α : Fin n_pos → ℂ) (hα : ∀ i, α i ≠ 0)
    (β : Fin n_neg → ℂ) (hβ : ∀ j, β j ≠ 0) :
    Real.log ‖(Matrix.diagonal α).det / (Matrix.diagonal β).det‖ =
      (Real.log q / 2) * (∑ i : Fin n_pos, weilWeightChar q (α i) -
        ∑ j : Fin n_neg, weilWeightChar q (β j)) := by
  have hlogq_ne : Real.log q ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  have hdet_pos : (Matrix.diagonal α).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hα i
  have hdet_neg : (Matrix.diagonal β).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hβ j
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hdet_pos) (norm_ne_zero_iff.mpr hdet_neg),
    Matrix.det_diagonal, Matrix.det_diagonal, norm_prod, norm_prod,
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (hα i)),
    Real.log_prod (fun j _ => norm_ne_zero_iff.mpr (hβ j))]
  unfold weilWeightChar
  simp only [← Finset.sum_div, ← Finset.mul_sum]
  have hfrac : ∀ A B : ℝ,
      A - B = (Real.log q / 2) * ((2 * A) / Real.log q - (2 * B) / Real.log q) := by
    intro A B
    field_simp [hlogq_ne]
  exact hfrac _ _

/-! ## 3. Correspondence with Chiral Hodge-Weyl Berezinian Conformal Anomaly -/

/-- Combines the graded Weil-weight Berezinian scaling law with the chiral Hodge-Weyl
    Berezinian conformal anomaly (`Tr(Γ Q)`). -/
theorem frobenius_weyl_berezinian_correspondence
    {n_pos n_neg : ℕ}
    (F_pos H_pos : Matrix (Fin n_pos) (Fin n_pos) ℂ) (hH_pos : H_pos.PosDef)
    (F_neg H_neg : Matrix (Fin n_neg) (Fin n_neg) ℂ) (hH_neg : H_neg.PosDef)
    (q : ℝ) (hq : 0 < q) (w : ℝ)
    (hs_pos : F_posᴴ * H_pos * F_pos = ((q ^ w : ℝ) : ℂ) • H_pos)
    (hs_neg : F_negᴴ * H_neg * F_neg = ((q ^ w : ℝ) : ℂ) • H_neg)
    (T : ChiralHodgeDrazinTriple (Fin n_pos ⊕ Fin n_neg) ℝ)
    (htr : Matrix.trace (gradedChiralOp (p := Fin n_pos) (q := Fin n_neg)) =
      Matrix.trace T.Γ)
    (β c : ℝ) (H_plus : Matrix (Fin n_pos) (Fin n_pos) ℝ)
    (H_minus : Matrix (Fin n_neg) (Fin n_neg) ℝ) :
    Real.log ‖F_pos.det / F_neg.det‖ = (((n_pos : ℝ) - n_neg) * w / 2) * Real.log q ∧
      gradedGibbsBerezinian β
          (H_plus + c • (1 : Matrix (Fin n_pos) (Fin n_pos) ℝ))
          (H_minus + c • (1 : Matrix (Fin n_neg) (Fin n_neg) ℝ)) =
        Real.exp (-β * c * Matrix.trace (T.Γ * T.Q)) *
          gradedGibbsBerezinian β H_plus H_minus := by
  exact ⟨graded_weil_berezinian_log F_pos H_pos hH_pos F_neg H_neg hH_neg q hq w hs_pos hs_neg,
    chiralHodge_weyl_berezinian_conformal_anomaly T htr β c H_plus H_minus⟩

end InfoGeometry.Arithmetic.AdelicFrobeniusBerezinianBridge
