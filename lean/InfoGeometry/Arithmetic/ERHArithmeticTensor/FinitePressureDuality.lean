/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Potential.Thermo
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite Tropical/Smooth Pressure Duality and Slope Activation

Finite-stage thermodynamic pressure functionals for arithmetic-tensor weight systems:

- `tropicalPressure`: tropical (max-plus) pressure `sup'_{i ∈ s} (c i + β * a i)`
- `smoothPressure`: smooth log-sum-exp pressure `log ∑_{i ∈ s} exp (c i + β * a i)`
- `gibbsEntropy`: finite Gibbs/Shannon entropy `- ∑_{i ∈ s} w i * log (w i)`
- `gibbsWeight`: normalized Gibbs probability weight `exp (c i + β * a i) / Z`
- `tropical_le_smoothPressure`, `smoothPressure_le_tropical_add_log_card`,
  `slope_activation_inequality`
- `finite_variational_pressure_inequality`, `finite_variational_pressure_eq_gibbs`
- `affine_pressure_gap_contradiction`
- `legendreModel_smoothPressure_fenchelGap_nonneg`: compatibility bridge to
  `InfoGeometry.LogPotential.LegendreModel`
-/

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

/-- Finite tropical (max-plus) pressure over a nonempty finite index set `s`. -/
noncomputable def tropicalPressure {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) : ℝ :=
  s.sup' hs (fun i => c i + β * a i)

/-- Finite smooth log-sum-exp pressure over a finite index set `s`. -/
noncomputable def smoothPressure {ι : Type*} (s : Finset ι)
    (c a : ι → ℝ) (β : ℝ) : ℝ :=
  Real.log (∑ i ∈ s, Real.exp (c i + β * a i))

/-- Finite Gibbs entropy `- ∑ i ∈ s, w i * Real.log (w i)`. -/
noncomputable def gibbsEntropy {ι : Type*} (s : Finset ι) (w : ι → ℝ) : ℝ :=
  - ∑ i ∈ s, w i * Real.log (w i)

/-- Normalized Gibbs probability weight attached to `(c, a, β)` on `s`. -/
noncomputable def gibbsWeight {ι : Type*} (s : Finset ι)
    (c a : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  Real.exp (c i + β * a i) / ∑ j ∈ s, Real.exp (c j + β * a j)

lemma gibbsWeight_nonneg {ι : Type*} (s : Finset ι) (c a : ι → ℝ) (β : ℝ) (i : ι) :
    0 ≤ gibbsWeight s c a β i := by
  unfold gibbsWeight
  have hnum : 0 ≤ Real.exp (c i + β * a i) := (Real.exp_pos _).le
  have hden : 0 ≤ ∑ j ∈ s, Real.exp (c j + β * a j) :=
    Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)
  exact div_nonneg hnum hden

lemma gibbsWeight_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) (i : ι) :
    0 < gibbsWeight s c a β i := by
  unfold gibbsWeight
  have ⟨j₀, hj₀⟩ := hs
  have hden_pos : 0 < ∑ j ∈ s, Real.exp (c j + β * a j) := by
    have hj₀_pos : 0 < Real.exp (c j₀ + β * a j₀) := Real.exp_pos _
    have hj₀_le : Real.exp (c j₀ + β * a j₀) ≤ ∑ j ∈ s, Real.exp (c j + β * a j) :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) hj₀
    exact lt_of_lt_of_le hj₀_pos hj₀_le
  exact div_pos (Real.exp_pos _) hden_pos

lemma gibbsWeight_sum_eq_one {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) :
    ∑ i ∈ s, gibbsWeight s c a β i = 1 := by
  unfold gibbsWeight
  have ⟨j₀, hj₀⟩ := hs
  have hden_pos : 0 < ∑ j ∈ s, Real.exp (c j + β * a j) := by
    have hj₀_pos : 0 < Real.exp (c j₀ + β * a j₀) := Real.exp_pos _
    have hj₀_le : Real.exp (c j₀ + β * a j₀) ≤ ∑ j ∈ s, Real.exp (c j + β * a j) :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) hj₀
    exact lt_of_lt_of_le hj₀_pos hj₀_le
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hden_pos)

/-- Tropical pressure is bounded above by smooth pressure. -/
theorem tropical_le_smoothPressure {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) :
    tropicalPressure s hs c a β ≤ smoothPressure s c a β := by
  unfold tropicalPressure smoothPressure
  refine Finset.sup'_le hs _ (fun i hi => ?_)
  have hexp_pos : 0 < Real.exp (c i + β * a i) := Real.exp_pos _
  have hle : Real.exp (c i + β * a i) ≤ ∑ j ∈ s, Real.exp (c j + β * a j) :=
    Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) hi
  have hlog : Real.log (Real.exp (c i + β * a i)) ≤
      Real.log (∑ j ∈ s, Real.exp (c j + β * a j)) :=
    Real.log_le_log hexp_pos hle
  rwa [Real.log_exp] at hlog

/-- Smooth pressure exceeds tropical pressure by at most `log (#s)`. -/
theorem smoothPressure_le_tropical_add_log_card {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) :
    smoothPressure s c a β ≤ tropicalPressure s hs c a β + Real.log (s.card : ℝ) := by
  unfold smoothPressure tropicalPressure
  have ⟨i₀, hi₀⟩ := hs
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (c i + β * a i) := by
    have hi₀_pos : 0 < Real.exp (c i₀ + β * a i₀) := Real.exp_pos _
    have hi₀_le : Real.exp (c i₀ + β * a i₀) ≤ ∑ i ∈ s, Real.exp (c i + β * a i) :=
      Finset.single_le_sum (fun i _ => (Real.exp_pos _).le) hi₀
    exact lt_of_lt_of_le hi₀_pos hi₀_le
  have hterm_le : ∀ i ∈ s,
      Real.exp (c i + β * a i) ≤ Real.exp (s.sup' hs (fun j => c j + β * a j)) := by
    intro i hi
    exact Real.exp_le_exp.mpr (Finset.le_sup' (fun j => c j + β * a j) hi)
  have hsum_le : ∑ i ∈ s, Real.exp (c i + β * a i) ≤
      (s.card : ℝ) * Real.exp (s.sup' hs (fun j => c j + β * a j)) := by
    calc
      ∑ i ∈ s, Real.exp (c i + β * a i)
          ≤ ∑ _i ∈ s, Real.exp (s.sup' hs (fun j => c j + β * a j)) :=
        Finset.sum_le_sum hterm_le
      _ = (s.card : ℝ) * Real.exp (s.sup' hs (fun j => c j + β * a j)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hlog : Real.log (∑ i ∈ s, Real.exp (c i + β * a i)) ≤
      Real.log ((s.card : ℝ) * Real.exp (s.sup' hs (fun j => c j + β * a j))) :=
    Real.log_le_log hsum_pos hsum_le
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  linarith

/-- Every active index `i ∈ s` has affine value bounded by both tropical and smooth pressure. -/
theorem slope_activation_inequality {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) :
    ∀ i ∈ s, c i + β * a i ≤ tropicalPressure s hs c a β ∧
      c i + β * a i ≤ smoothPressure s c a β := by
  intro i hi
  have h_trop : c i + β * a i ≤ tropicalPressure s hs c a β :=
    Finset.le_sup' (fun j => c j + β * a j) hi
  have h_smooth : c i + β * a i ≤ smoothPressure s c a β :=
    h_trop.trans (tropical_le_smoothPressure s hs c a β)
  exact ⟨h_trop, h_smooth⟩

/-- Finite Gibbs / Fenchel-Young variational pressure inequality. -/
theorem finite_variational_pressure_inequality {ι : Type*} (s : Finset ι)
    (c a w : ι → ℝ) (β : ℝ)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * c i + β * (∑ i ∈ s, w i * a i) + gibbsEntropy s w ≤
      smoothPressure s c a β := by
  have hs : s.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp h_empty, Finset.sum_empty] at hw_sum
    norm_num at hw_sum
  have ⟨i₀, hi₀⟩ := hs
  let Z : ℝ := ∑ j ∈ s, Real.exp (c j + β * a j)
  have hZ_pos : 0 < Z := by
    have hi₀_pos : 0 < Real.exp (c i₀ + β * a i₀) := Real.exp_pos _
    have hi₀_le : Real.exp (c i₀ + β * a i₀) ≤ Z :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) hi₀
    exact lt_of_lt_of_le hi₀_pos hi₀_le
  have hterm : ∀ i ∈ s,
      w i * (c i + β * a i) - w i * Real.log (w i) - w i * Real.log Z ≤
        gibbsWeight s c a β i - w i := by
    intro i hi
    have hp_pos : 0 < gibbsWeight s c a β i := gibbsWeight_pos s hs c a β i
    rcases eq_or_lt_of_le (hw_nonneg i hi) with hwi_zero | hwi_pos
    · rw [← hwi_zero]
      linarith [hp_pos]
    · have hratio_pos : 0 < gibbsWeight s c a β i / w i := div_pos hp_pos hwi_pos
      have hgibbs_step : Real.log (gibbsWeight s c a β i / w i) ≤
          gibbsWeight s c a β i / w i - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have hmul : w i * Real.log (gibbsWeight s c a β i / w i) ≤
          w i * (gibbsWeight s c a β i / w i - 1) :=
        mul_le_mul_of_nonneg_left hgibbs_step hwi_pos.le
      have hp_log : Real.log (gibbsWeight s c a β i) = c i + β * a i - Real.log Z := by
        unfold gibbsWeight
        rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]
      rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hwi_pos), hp_log] at hmul
      have hrhs : w i * (gibbsWeight s c a β i / w i - 1) = gibbsWeight s c a β i - w i := by
        field_simp [ne_of_gt hwi_pos]
      rw [hrhs] at hmul
      linarith
  have hsum_le : ∑ i ∈ s, (w i * (c i + β * a i) - w i * Real.log (w i) - w i * Real.log Z) ≤
      ∑ i ∈ s, (gibbsWeight s c a β i - w i) :=
    Finset.sum_le_sum hterm
  have hrhs_zero : ∑ i ∈ s, (gibbsWeight s c a β i - w i) = 0 := by
    rw [Finset.sum_sub_distrib, gibbsWeight_sum_eq_one s hs c a β, hw_sum, sub_self]
  have hlhs_expand :
      ∑ i ∈ s, (w i * (c i + β * a i) - w i * Real.log (w i) - w i * Real.log Z) =
        ∑ i ∈ s, w i * c i + β * (∑ i ∈ s, w i * a i) + gibbsEntropy s w - Real.log Z := by
    unfold gibbsEntropy
    have hsplit1 : ∑ i ∈ s, (w i * (c i + β * a i) - w i * Real.log (w i) - w i * Real.log Z) =
        ∑ i ∈ s, w i * (c i + β * a i) - ∑ i ∈ s, w i * Real.log (w i) -
          ∑ i ∈ s, w i * Real.log Z := by
      simp only [Finset.sum_sub_distrib]
    have hsplit2 : ∑ i ∈ s, w i * (c i + β * a i) =
        ∑ i ∈ s, w i * c i + β * (∑ i ∈ s, w i * a i) := by
      calc
        ∑ i ∈ s, w i * (c i + β * a i)
            = ∑ i ∈ s, (w i * c i + β * (w i * a i)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        _ = ∑ i ∈ s, w i * c i + ∑ i ∈ s, β * (w i * a i) := Finset.sum_add_distrib
        _ = ∑ i ∈ s, w i * c i + β * (∑ i ∈ s, w i * a i) := by rw [Finset.mul_sum]
    have hsplit3 : ∑ i ∈ s, w i * Real.log Z = Real.log Z := by
      rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [hsplit1, hsplit2, hsplit3]
    ring
  rw [hlhs_expand, hrhs_zero] at hsum_le
  have hsmooth : smoothPressure s c a β = Real.log Z := rfl
  linarith

/-- Variational equality holds at the normalized Gibbs weight `gibbsWeight s c a β`. -/
theorem finite_variational_pressure_eq_gibbs {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (c a : ι → ℝ) (β : ℝ) :
    ∑ i ∈ s, gibbsWeight s c a β i * c i +
      β * (∑ i ∈ s, gibbsWeight s c a β i * a i) +
      gibbsEntropy s (gibbsWeight s c a β) =
      smoothPressure s c a β := by
  have ⟨i₀, hi₀⟩ := hs
  let Z : ℝ := ∑ j ∈ s, Real.exp (c j + β * a j)
  have hZ_pos : 0 < Z := by
    have hi₀_pos : 0 < Real.exp (c i₀ + β * a i₀) := Real.exp_pos _
    have hi₀_le : Real.exp (c i₀ + β * a i₀) ≤ Z :=
      Finset.single_le_sum (fun j _ => (Real.exp_pos _).le) hi₀
    exact lt_of_lt_of_le hi₀_pos hi₀_le
  have hlog_w : ∀ i ∈ s,
      Real.log (gibbsWeight s c a β i) = c i + β * a i - Real.log Z := by
    intro i _
    unfold gibbsWeight
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ_pos), Real.log_exp]
  have hentropy : gibbsEntropy s (gibbsWeight s c a β) =
      - (∑ i ∈ s, gibbsWeight s c a β i * c i +
          β * (∑ i ∈ s, gibbsWeight s c a β i * a i)) + Real.log Z := by
    unfold gibbsEntropy
    have hcongr : ∑ i ∈ s, gibbsWeight s c a β i * Real.log (gibbsWeight s c a β i) =
        ∑ i ∈ s, (gibbsWeight s c a β i * c i + β * (gibbsWeight s c a β i * a i) -
          gibbsWeight s c a β i * Real.log Z) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [hlog_w i hi]
      ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, gibbsWeight_sum_eq_one s hs c a β, one_mul]
    ring
  rw [hentropy]
  have hsmooth : smoothPressure s c a β = Real.log Z := rfl
  rw [hsmooth]
  ring

/-- Incompatible asymptotic affine upper/lower slopes on `[β₀, ∞)` yield `False`. -/
theorem affine_pressure_gap_contradiction
    (H : ℝ → ℝ) (β₀ κ_upper C_upper κ_lower C_lower : ℝ)
    (h_upper : ∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper)
    (h_lower : ∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β)
    (h_excess : κ_upper < κ_lower) : False := by
  have h_diff_pos : 0 < κ_lower - κ_upper := sub_pos.mpr h_excess
  let β : ℝ := max β₀ ((C_upper - C_lower) / (κ_lower - κ_upper) + 1)
  have hβ₀ : β₀ ≤ β := le_max_left _ _
  have hβ_gt : (C_upper - C_lower) / (κ_lower - κ_upper) < β := by
    have h1 : (C_upper - C_lower) / (κ_lower - κ_upper) <
        (C_upper - C_lower) / (κ_lower - κ_upper) + 1 := by linarith
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  have h_gap_gt : C_upper - C_lower < β * (κ_lower - κ_upper) :=
    (div_lt_iff₀ h_diff_pos).mp hβ_gt
  have hu := h_upper β hβ₀
  have hl := h_lower β hβ₀
  linarith

/-- Compatibility bridge to `InfoGeometry.LogPotential.LegendreModel` when its potential
matches `smoothPressure s c a`. -/
theorem legendreModel_smoothPressure_fenchelGap_nonneg
    {ι : Type*} (s : Finset ι) (c a : ι → ℝ)
    (M : InfoGeometry.LogPotential.LegendreModel)
    (hψ : M.L.ψ = smoothPressure s c a) (θ η : ℝ) :
    0 ≤ smoothPressure s c a θ + M.φ η - θ * η := by
  have h := M.fenchelGap_nonneg θ η
  rw [InfoGeometry.LogPotential.LegendreModel.fenchelGap_def, hψ] at h
  exact h

end InfoGeometry.Arithmetic.ERHArithmeticTensor
