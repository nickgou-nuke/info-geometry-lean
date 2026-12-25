/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace PrimeLeeYangRHAndLogCFT

open Matrix Complex

section CayleyCriticalCircleNative

def cayleyToCircle (s : ℂ) : ℂ :=
  (1 - s) / s

def circleToStrip (z : ℂ) : ℂ :=
  1 / (1 + z)

theorem cayley_inv_left {s : ℂ} (hs : s ≠ 0) :
    circleToStrip (cayleyToCircle s) = s := by
  unfold circleToStrip cayleyToCircle
  have h1 : 1 + (1 - s) / s = 1 / s := by
    field_simp [hs]
    ring
  rw [h1, one_div_one_div]

theorem cayley_inv_right {z : ℂ} (hz : z ≠ -1) :
    cayleyToCircle (circleToStrip z) = z := by
  unfold cayleyToCircle circleToStrip
  have hz1 : 1 + z ≠ 0 := fun h0 => hz (eq_neg_of_add_eq_zero_right h0)
  field_simp [hz1]
  ring

theorem cayley_symmetry_one_sub {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    cayleyToCircle (1 - s) = (cayleyToCircle s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  unfold cayleyToCircle
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]
  ring

theorem circleToStrip_symmetry_inv {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ -1) :
    circleToStrip (z⁻¹) = 1 - circleToStrip z := by
  unfold circleToStrip
  have hz1' : 1 + z ≠ 0 := fun h0 => hz1 (eq_neg_of_add_eq_zero_right h0)
  have hinv : 1 + z⁻¹ = (1 + z) / z := by
    field_simp [hz0]
    ring
  rw [hinv, one_div_div]
  field_simp [hz1']
  ring

private theorem normSq_one_sub_sub_normSq (s : ℂ) :
    Complex.normSq (1 - s) - Complex.normSq s = 1 - 2 * s.re := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  ring

theorem cayley_norm_trichotomy {s : ℂ} (hs : s ≠ 0) :
    (‖cayleyToCircle s‖ = 1 ↔ s.re = 1 / 2) ∧
      (‖cayleyToCircle s‖ < 1 ↔ 1 / 2 < s.re) ∧
      (1 < ‖cayleyToCircle s‖ ↔ s.re < 1 / 2) := by
  have hs_norm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hns_diff := normSq_one_sub_sub_normSq s
  have hns_eq : Complex.normSq (1 - s) = ‖1 - s‖ ^ 2 := Complex.normSq_eq_norm_sq (1 - s)
  have hns_eq2 : Complex.normSq s = ‖s‖ ^ 2 := Complex.normSq_eq_norm_sq s
  unfold cayleyToCircle
  rw [norm_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_one_iff_eq hs_norm_pos.ne']
    constructor
    · intro heq
      have hsq : ‖1 - s‖ ^ 2 = ‖s‖ ^ 2 := by rw [heq]
      rw [← hns_eq, ← hns_eq2] at hsq
      linarith
    · intro hre
      have hsq : ‖1 - s‖ ^ 2 = ‖s‖ ^ 2 := by
        rw [← hns_eq, ← hns_eq2]; linarith
      have hdiff : (‖1 - s‖ - ‖s‖) * (‖1 - s‖ + ‖s‖) = 0 := by linarith
      have hsum_pos : ‖1 - s‖ + ‖s‖ ≠ 0 := by linarith [norm_nonneg (1 - s)]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hsum_pos)
  · rw [div_lt_one hs_norm_pos]
    constructor
    · intro hlt
      have hsq : ‖1 - s‖ ^ 2 < ‖s‖ ^ 2 := by nlinarith [norm_nonneg (1 - s)]
      rw [← hns_eq, ← hns_eq2] at hsq
      linarith
    · intro hre
      have hsq : ‖1 - s‖ ^ 2 < ‖s‖ ^ 2 := by
        rw [← hns_eq, ← hns_eq2]; linarith
      have hdiff : (‖1 - s‖ - ‖s‖) * (‖1 - s‖ + ‖s‖) < 0 := by linarith
      have hsum_pos : 0 < ‖1 - s‖ + ‖s‖ := by linarith [norm_nonneg (1 - s)]
      exact sub_neg.mp ((mul_neg_iff.mp hdiff).resolve_left (fun hc => by linarith)).1
  · rw [one_lt_div hs_norm_pos]
    constructor
    · intro hlt
      have hsq : ‖s‖ ^ 2 < ‖1 - s‖ ^ 2 := by nlinarith [norm_nonneg (1 - s)]
      rw [← hns_eq, ← hns_eq2] at hsq
      linarith
    · intro hre
      have hsq : ‖s‖ ^ 2 < ‖1 - s‖ ^ 2 := by
        rw [← hns_eq, ← hns_eq2]; linarith
      have hdiff : 0 < (‖1 - s‖ - ‖s‖) * (‖1 - s‖ + ‖s‖) := by linarith
      have hsum_pos : 0 < ‖1 - s‖ + ‖s‖ := by linarith [norm_nonneg (1 - s)]
      exact sub_pos.mp (pos_of_mul_pos_left hdiff hsum_pos.le)

theorem circleToStrip_trichotomy {z : ℂ} (hz : z ≠ -1) :
    (‖z‖ = 1 ↔ (circleToStrip z).re = 1 / 2) ∧
      (‖z‖ < 1 ↔ 1 / 2 < (circleToStrip z).re) ∧
      (1 < ‖z‖ ↔ (circleToStrip z).re < 1 / 2) := by
  have hz1 : 1 + z ≠ 0 := fun h0 => hz (eq_neg_of_add_eq_zero_right h0)
  have hs0 : circleToStrip z ≠ 0 := by
    unfold circleToStrip
    exact one_div_ne_zero hz1
  have htri := cayley_norm_trichotomy hs0
  rwa [cayley_inv_right hz] at htri

theorem primeFugacity_unitCircle_iff_criticalLine {p : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    ‖(p : ℂ) ^ (1 / 2 - s)‖ = 1 ↔ s.re = 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hp
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.sub_re,
    show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  constructor
  · intro h1
    have hpow : (p : ℝ) ^ (1 / 2 - s.re) = (p : ℝ) ^ (0 : ℝ) := by simpa using h1
    have hre : 1 / 2 - s.re = 0 :=
      (Real.rpow_right_inj hp_pos hp_gt1.ne').mp hpow
    linarith
  · intro hs
    rw [hs, sub_self, Real.rpow_zero]

end CayleyCriticalCircleNative

section MathlibZetaAndCompletedZetaBridge

theorem re_mem_strip_of_nontrivial {s : ℂ} (hz : riemannZeta s = 0)
    (ht : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    by_cases h0 : s = 0
    · subst h0
      rw [riemannZeta_zero] at hz
      norm_num at hz
    · let w : ℂ := 1 - s
      have hw_re : 1 ≤ w.re := by simp only [w, Complex.sub_re, Complex.one_re]; linarith
      have hw_ne : w ≠ 0 := fun h => by
        rw [h, Complex.zero_re] at hw_re; linarith
      have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re
      have hΓw : w.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      have hΛw : completedRiemannZeta w ≠ 0 := by
        rw [riemannZeta_def_of_ne_zero hw_ne] at hζw
        exact fun h0' => hζw (by rw [h0', zero_div])
      have hΛs : completedRiemannZeta s ≠ 0 := by
        simpa [w, completedRiemannZeta_one_sub s] using hΛw
      rw [riemannZeta_def_of_ne_zero h0] at hz
      have hΓs : s.Gammaℝ = 0 := by
        by_contra hne
        exact hΛs (by
          calc completedRiemannZeta s = (completedRiemannZeta s / s.Gammaℝ) * s.Gammaℝ :=
                (div_mul_cancel₀ _ hne).symm
            _ = 0 := by rw [hz, zero_mul])
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hΓs
      rcases n with _ | m
      · exact h0 (by simpa using hn)
      · exact ht ⟨m, by rw [hn]; push_cast; ring⟩
  · by_cases hs1 : s = 1
    · exact absurd hs1 h1
    · by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz

theorem riemannHypothesis_iff_strip :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hs0 hs1 hz
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by
        simp [Complex.mul_re, Complex.add_re]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hs1; exact lt_irrefl 1 hs1
    exact hRH s hz htriv hs_ne1
  · intro hstrip s hz ht h1
    obtain ⟨hs0, hs1⟩ := re_mem_strip_of_nontrivial hz ht h1
    exact hstrip s hs0 hs1 hz

theorem riemannHypothesis_iff_completedRiemannZeta :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → completedRiemannZeta s = 0 → s.re = 1 / 2 := by
  rw [riemannHypothesis_iff_strip]
  constructor
  · intro hstrip s hs0 hs1 hΛ
    have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; exact lt_irrefl 0 hs0
    have hζ : riemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne, hΛ, zero_div]
    exact hstrip s hs0 hs1 hζ
  · intro hcomp s hs0 hs1 hζ
    have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; exact lt_irrefl 0 hs0
    have hΓ : s.Gammaℝ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have hΛ : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne] at hζ
      exact (div_eq_zero_iff.mp hζ).resolve_right hΓ
    exact hcomp s hs0 hs1 hΛ

theorem riemannHypothesis_iff_cayley_unitCircle :
    RiemannHypothesis ↔
      ∀ z : ℂ, z ≠ -1 →
        0 < (circleToStrip z).re → (circleToStrip z).re < 1 →
        completedRiemannZeta (circleToStrip z) = 0 → ‖z‖ = 1 := by
  rw [riemannHypothesis_iff_completedRiemannZeta]
  constructor
  · intro hcomp z hz1 hre0 hre1 hΛ
    exact (circleToStrip_trichotomy hz1).1.mpr (hcomp (circleToStrip z) hre0 hre1 hΛ)
  · intro hcirc s hs0 hs1 hΛ
    have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; exact lt_irrefl 0 hs0
    have hzn1 : cayleyToCircle s ≠ -1 := by
      intro hneg
      unfold cayleyToCircle at hneg
      have hmul := congrArg (fun w => s * w) hneg
      have h1 : s * ((1 - s) / s) = 1 - s := mul_div_cancel₀ _ hs_ne
      rw [h1] at hmul
      have h0 : (1 : ℂ) = 0 := by linear_combination hmul
      norm_num at h0
    have hinv := cayley_inv_left hs_ne
    have hre_half : (circleToStrip (cayleyToCircle s)).re = 1 / 2 :=
      (circleToStrip_trichotomy hzn1).1.mp
        (hcirc (cayleyToCircle s) hzn1 (by rwa [hinv]) (by rwa [hinv]) (by rwa [hinv]))
    rwa [hinv] at hre_half

end MathlibZetaAndCompletedZetaBridge

section LeeYangConvergenceSocketAndReverseWitness

structure ConvergenceSocket where
  readout : ℂ → ℂ
  zeroFree_interior : ∀ z : ℂ, z ≠ -1 →
    0 < (circleToStrip z).re → (circleToStrip z).re < 1 →
    ‖z‖ < 1 → readout z ≠ 0
  zeroFree_exterior : ∀ z : ℂ, z ≠ -1 →
    0 < (circleToStrip z).re → (circleToStrip z).re < 1 →
    1 < ‖z‖ → readout z ≠ 0
  xi_zero_iff_readout_zero : ∀ s : ℂ, 0 < s.re → s.re < 1 →
    (completedRiemannZeta s = 0 ↔ readout (cayleyToCircle s) = 0)

theorem rh_of_convergenceSocket (S : ConvergenceSocket) : RiemannHypothesis := by
  rw [riemannHypothesis_iff_cayley_unitCircle]
  intro z hz1 hre0 hre1 hΛ
  have hs0 : circleToStrip z ≠ 0 := by
    unfold circleToStrip
    exact one_div_ne_zero (fun h0 => hz1 (eq_neg_of_add_eq_zero_right h0))
  have hread : S.readout z = 0 := by
    have hiff := S.xi_zero_iff_readout_zero (circleToStrip z) hre0 hre1
    rw [cayley_inv_right hz1] at hiff
    exact hiff.mp hΛ
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact absurd hread (S.zeroFree_interior z hz1 hre0 hre1 hlt)
  · exact heq
  · exact absurd hread (S.zeroFree_exterior z hz1 hre0 hre1 hgt)

def convergenceSocket_of_rh (hRH : RiemannHypothesis) : ConvergenceSocket where
  readout z := completedRiemannZeta (circleToStrip z)
  zeroFree_interior z hz1 hre0 hre1 hlt h0 := by
    have h1 := (riemannHypothesis_iff_cayley_unitCircle.mp hRH) z hz1 hre0 hre1 h0
    linarith
  zeroFree_exterior z hz1 hre0 hre1 hgt h0 := by
    have h1 := (riemannHypothesis_iff_cayley_unitCircle.mp hRH) z hz1 hre0 hre1 h0
    linarith
  xi_zero_iff_readout_zero s hs0 _ := by
    have hs_ne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; exact lt_irrefl 0 hs0
    rw [cayley_inv_left hs_ne]

theorem convergenceSocket_iff_rh : Nonempty ConvergenceSocket ↔ RiemannHypothesis :=
  ⟨fun ⟨S⟩ => rh_of_convergenceSocket S, fun h => ⟨convergenceSocket_of_rh h⟩⟩

end LeeYangConvergenceSocketAndReverseWitness

section LehmerCoalescenceLogCFTAndDrazinBridge

def logJordanN : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

def logJordanNLower : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 1, 0]

theorem logJordanN_noncomm_witness :
    logJordanN * logJordanNLower ≠ logJordanNLower * logJordanN := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [logJordanN, logJordanNLower, Matrix.mul_apply, Fin.sum_univ_two] at h00

def lehmerTransfer (t₁ t₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 / 2 + Complex.I * t₁, 1; 0, 1 / 2 + Complex.I * t₂]

theorem logJordanN_sq : logJordanN * logJordanN = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [logJordanN, Matrix.mul_apply, Fin.sum_univ_two]

theorem lehmerTransfer_charpoly (t₁ t₂ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - lehmerTransfer t₁ t₂).det =
      (z - (1 / 2 + Complex.I * t₁)) * (z - (1 / 2 + Complex.I * t₂)) := by
  rw [Matrix.det_fin_two]
  simp [lehmerTransfer]

theorem lehmerCoalescence_jordan_decomposition (t₀ : ℝ) :
    let s₀ : ℂ := 1 / 2 + Complex.I * t₀
    lehmerTransfer t₀ t₀ = s₀ • 1 + logJordanN ∧
      (lehmerTransfer t₀ t₀ - s₀ • 1) ^ 2 = 0 ∧
      cayleyToCircle s₀ * star (cayleyToCircle s₀) = 1 := by
  intro s₀
  have h1 : lehmerTransfer t₀ t₀ = s₀ • 1 + logJordanN := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s₀, lehmerTransfer, logJordanN]
  have h2 : (lehmerTransfer t₀ t₀ - s₀ • 1) ^ 2 = 0 := by
    rw [h1, add_sub_cancel_left, sq, logJordanN_sq]
  have hs0_ne : s₀ ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [s₀] at hre
  have hnorm1 : ‖cayleyToCircle s₀‖ = 1 :=
    (cayley_norm_trichotomy hs0_ne).1.mpr (by simp [s₀])
  have h3 : cayleyToCircle s₀ * star (cayleyToCircle s₀) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow,
      Complex.ofReal_one]
  exact ⟨h1, h2, h3⟩

section LehmerExp

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem lehmerCoalescence_unipotent_flow (t₀ : ℝ) (τ : ℂ) :
    let s₀ : ℂ := 1 / 2 + Complex.I * t₀
    NormedSpace.exp (τ • lehmerTransfer t₀ t₀) =
      Complex.exp (τ * s₀) • (1 + τ • logJordanN) := by
  intro s₀
  rw [(lehmerCoalescence_jordan_decomposition t₀).1, smul_add, smul_smul]
  change NormedSpace.exp ((τ * s₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + τ • logJordanN) = _
  have hcomm : Commute ((τ * s₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (τ • logJordanN) := by
    unfold Commute SemiconjBy
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_comm]
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have hexp_s : NormedSpace.exp ((τ * s₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp (τ * s₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hdiag : (τ * s₀) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal (fun _ => τ * s₀) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hexp_n : NormedSpace.exp (τ • logJordanN) = 1 + τ • logJordanN := by
    have hexp : NormedSpace.exp (τ • logJordanN) =
        ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • (τ • logJordanN) ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℂ) (τ • logJordanN)
    have hsq : (τ • logJordanN) ^ 2 = 0 := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, logJordanN_sq, smul_zero, smul_zero]
    have hzero : ∀ n : ℕ, n ∉ Finset.range 2 → ((Nat.factorial n : ℂ)⁻¹) • (τ • logJordanN) ^ n = 0 := by
      intro n hn
      have hge : 2 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; exact hn
      have hpow : (τ • logJordanN) ^ n = 0 := by
        rw [← Nat.add_sub_cancel' hge, pow_add, hsq, Matrix.zero_mul]
      rw [hpow, smul_zero]
    rw [hexp, tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  rw [hexp_s, hexp_n, Matrix.smul_mul, Matrix.one_mul]

end LehmerExp

end LehmerCoalescenceLogCFTAndDrazinBridge

end PrimeLeeYangRHAndLogCFT
