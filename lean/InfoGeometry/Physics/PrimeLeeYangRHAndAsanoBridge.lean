/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

namespace PrimeLeeYangRHAndAsanoBridge

open Matrix

private theorem normSq_eq_norm_sq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := by
  have h1 : ‖z * star z‖ = Complex.normSq z := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg z)]
  rw [norm_mul, norm_star, ← sq] at h1
  exact h1

section RiemannZetaMathlibAlignment

private theorem gammaR_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Complex.Gammaℝ s ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos hs

theorem completedRiemannZeta_zero_iff_zeta_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hs; exact lt_irrefl 0 hs
  have hG : Complex.Gammaℝ s ≠ 0 := gammaR_ne_zero_of_re_pos hs
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right hG⟩

theorem rh_iff_criticalStrip_zeros_on_line :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hs0 hs1 hzeta
    have hnotriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      rw [hn] at hs0
      simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
        Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.add_im,
        Complex.natCast_im, Complex.one_im, add_zero] at hs0
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hne1 : s ≠ 1 := fun h1 => by rw [h1, Complex.one_re] at hs1; exact lt_irrefl 1 hs1
    exact hRH s hzeta hnotriv hne1
  · intro hstrip s hzeta hnotriv hne1
    have hs0 : 0 < s.re := by
      by_contra hle
      push Not at hle
      exact hnotriv ((riemannZeta_eq_zero_iff_of_re_nonpos hle).mp hzeta)
    have hs1 : s.re < 1 := by
      by_contra hge
      push Not at hge
      exact riemannZeta_ne_zero_of_one_le_re hge hzeta
    exact hstrip s hs0 hs1 hzeta

theorem rh_iff_rightHalfStrip_nonvanishing :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → completedRiemannZeta s ≠ 0 := by
  rw [rh_iff_criticalStrip_zeros_on_line]
  constructor
  · intro hstrip s hs_gt hs_lt hcomp
    have hpos : 0 < s.re := by linarith
    have hzeta : riemannZeta s = 0 :=
      (completedRiemannZeta_zero_iff_zeta_zero_of_re_pos hpos).mp hcomp
    have heq := hstrip s hpos hs_lt hzeta
    linarith
  · intro hright s hs0 hs1 hzeta
    have hcomp : completedRiemannZeta s = 0 :=
      (completedRiemannZeta_zero_iff_zeta_zero_of_re_pos hs0).mpr hzeta
    rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · have h1s_gt : 1 / 2 < (1 - s).re := by simp; linarith
      have h1s_lt : (1 - s).re < 1 := by simp; linarith
      have h1s_comp : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub, hcomp]
      exact absurd h1s_comp (hright (1 - s) h1s_gt h1s_lt)
    · exact heq
    · exact absurd hcomp (hright s hgt hs1)

end RiemannZetaMathlibAlignment

section CayleyCriticalCircleAndConvergenceSocket

def cayleyToHalfPlane (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) + (z - 1) / (z + 1)

def cayleyFromHalfPlane (s : ℂ) : ℂ :=
  (s + 1 / 2) / (3 / 2 - s)

theorem cayley_left_inv {z : ℂ} (hz : z + 1 ≠ 0) :
    cayleyFromHalfPlane (cayleyToHalfPlane z) = z := by
  unfold cayleyFromHalfPlane cayleyToHalfPlane
  field_simp [hz]
  ring

theorem cayley_right_inv {s : ℂ} (hs : 3 / 2 - s ≠ 0) :
    cayleyToHalfPlane (cayleyFromHalfPlane s) = s := by
  unfold cayleyToHalfPlane cayleyFromHalfPlane
  have hadd : (s + 1 / 2) / (3 / 2 - s) + 1 = 2 / (3 / 2 - s) := by
    conv_lhs => rhs; rw [← div_self hs]
    rw [← add_div]
    congr 1
    ring
  have hsub : (s + 1 / 2) / (3 / 2 - s) - 1 = (2 * s - 1) / (3 / 2 - s) := by
    conv_lhs => rhs; rw [← div_self hs]
    rw [← sub_div]
    congr 1
    ring
  rw [hadd, hsub, div_div_div_cancel_right₀ hs]
  ring

private theorem cayleyToHalfPlane_re {z : ℂ} (hz : z + 1 ≠ 0) :
    (cayleyToHalfPlane z).re - 1 / 2 =
      (‖z‖ ^ 2 - 1) / Complex.normSq (z + 1) := by
  have hns : Complex.normSq (z + 1) ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  have hdiv : ((z - 1) / (z + 1)).re = (Complex.normSq z - 1) / Complex.normSq (z + 1) := by
    rw [Complex.div_re, Complex.normSq_apply z, Complex.normSq_apply (z + 1)]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, sub_zero, add_zero]
    field_simp [hns]
    ring
  rw [cayleyToHalfPlane, Complex.add_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
    hdiv, normSq_eq_norm_sq]
  ring

theorem cayleyToHalfPlane_norm_lt_iff {z : ℂ} (hz : z + 1 ≠ 0) :
    ‖z‖ < 1 ↔ (cayleyToHalfPlane z).re < 1 / 2 := by
  have hden : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hz
  have hre := cayleyToHalfPlane_re hz
  have h1 : ‖z‖ < 1 ↔ ‖z‖ ^ 2 - 1 < 0 := by
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have h2 : (‖z‖ ^ 2 - 1) / Complex.normSq (z + 1) < 0 ↔ ‖z‖ ^ 2 - 1 < 0 := by
    rw [div_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · exact absurd hden (not_lt_of_ge hneg.le)
      · exact hneg
    · intro hneg
      exact Or.inr ⟨hneg, hden⟩
  rw [h1, ← h2, ← hre]
  constructor <;> intro h <;> linarith

theorem cayleyToHalfPlane_norm_eq_iff {z : ℂ} (hz : z + 1 ≠ 0) :
    ‖z‖ = 1 ↔ (cayleyToHalfPlane z).re = 1 / 2 := by
  have hden : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hz
  have hre := cayleyToHalfPlane_re hz
  have h1 : ‖z‖ = 1 ↔ ‖z‖ ^ 2 - 1 = 0 := by
    constructor
    · intro h; rw [h]; norm_num
    · intro h; nlinarith [norm_nonneg z]
  have h2 : (‖z‖ ^ 2 - 1) / Complex.normSq (z + 1) = 0 ↔ ‖z‖ ^ 2 - 1 = 0 := by
    rw [div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hden.ne', fun h => Or.inl h⟩
  rw [h1, ← h2, ← hre]
  constructor <;> intro h <;> linarith

theorem cayleyToHalfPlane_norm_gt_iff {z : ℂ} (hz : z + 1 ≠ 0) :
    1 < ‖z‖ ↔ 1 / 2 < (cayleyToHalfPlane z).re := by
  have hden : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr hz
  have hre := cayleyToHalfPlane_re hz
  have h1 : 1 < ‖z‖ ↔ 0 < ‖z‖ ^ 2 - 1 := by
    constructor
    · intro h; nlinarith [norm_nonneg z]
    · intro h; nlinarith [norm_nonneg z]
  have h2 : 0 < (‖z‖ ^ 2 - 1) / Complex.normSq (z + 1) ↔ 0 < ‖z‖ ^ 2 - 1 := by
    rw [div_pos_iff]
    constructor
    · rintro (⟨hpos, _⟩ | ⟨_, hneg⟩)
      · exact hpos
      · exact absurd hden (not_lt_of_ge hneg.le)
    · intro hpos
      exact Or.inl ⟨hpos, hden⟩
  rw [h1, ← h2, ← hre]
  constructor <;> intro h <;> linarith

theorem cayleyFromHalfPlane_norm_eq_iff {s : ℂ} (hs : 3 / 2 - s ≠ 0) :
    ‖cayleyFromHalfPlane s‖ = 1 ↔ s.re = 1 / 2 := by
  have hz : cayleyFromHalfPlane s + 1 ≠ 0 := by
    unfold cayleyFromHalfPlane
    intro h0
    have hmul : (s + 1 / 2) + (3 / 2 - s) = 0 := by
      have := congrArg (fun x => x * (3 / 2 - s)) h0
      rw [add_mul, div_mul_cancel₀ _ hs, one_mul, zero_mul] at this
      exact this
    have htwo : (2 : ℂ) = 0 := by linear_combination hmul
    norm_num at htwo
  rw [cayleyToHalfPlane_norm_eq_iff hz, cayley_right_inv hs]

theorem cayleyFromHalfPlane_norm_gt_iff {s : ℂ} (hs : 3 / 2 - s ≠ 0) :
    1 < ‖cayleyFromHalfPlane s‖ ↔ 1 / 2 < s.re := by
  have hz : cayleyFromHalfPlane s + 1 ≠ 0 := by
    unfold cayleyFromHalfPlane
    intro h0
    have hmul : (s + 1 / 2) + (3 / 2 - s) = 0 := by
      have := congrArg (fun x => x * (3 / 2 - s)) h0
      rw [add_mul, div_mul_cancel₀ _ hs, one_mul, zero_mul] at this
      exact this
    have htwo : (2 : ℂ) = 0 := by linear_combination hmul
    norm_num at htwo
  rw [cayleyToHalfPlane_norm_gt_iff hz, cayley_right_inv hs]

def localPrimeFugacity (p : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-(s - 1 / 2) * (Real.log p : ℂ))

theorem localPrimeFugacity_unit_circle_iff {p : ℕ} (hp : 1 < p) (s : ℂ) :
    ‖localPrimeFugacity p s‖ = 1 ↔ s.re = 1 / 2 := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hlog : 0 < Real.log p := Real.log_pos hpR
  unfold localPrimeFugacity
  rw [Complex.norm_exp]
  have hre : (-(s - 1 / 2) * (Real.log p : ℂ)).re = -(s.re - 1 / 2) * Real.log p := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, Complex.sub_re, show (1 / 2 : ℂ).re = 1 / 2 by norm_num]
  rw [hre, Real.exp_eq_one_iff, neg_mul, neg_eq_zero, mul_eq_zero]
  constructor
  · rintro (h | h0)
    · linarith
    · exact absurd h0 hlog.ne'
  · intro hs
    left
    linarith

theorem rh_of_leeYang_exterior_bridge
    (F : ℂ → ℂ)
    (heq : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → (completedRiemannZeta s = 0 ↔ F (cayleyFromHalfPlane s) = 0))
    (hExt : ∀ z : ℂ, 1 < ‖z‖ → F z ≠ 0) :
    RiemannHypothesis := by
  rw [rh_iff_rightHalfStrip_nonvanishing]
  intro s hs_gt hs_lt hcomp
  have hs32 : 3 / 2 - s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hz_gt : 1 < ‖cayleyFromHalfPlane s‖ := (cayleyFromHalfPlane_norm_gt_iff hs32).mpr hs_gt
  have hF0 : F (cayleyFromHalfPlane s) = 0 := (heq s hs_gt hs_lt).mp hcomp
  exact hExt (cayleyFromHalfPlane s) hz_gt hF0

theorem hadamard_root_on_unit_circle_of_RH (hRH : RiemannHypothesis)
    {s : ℂ} (hzeta : riemannZeta s = 0)
    (hnotriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hne1 : s ≠ 1) :
    ‖cayleyFromHalfPlane s‖ = 1 := by
  have hs_re : s.re = 1 / 2 := hRH s hzeta hnotriv hne1
  have hs32 : 3 / 2 - s ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  exact (cayleyFromHalfPlane_norm_eq_iff hs32).mpr hs_re

theorem hadamard_factor_cayley_zeros_on_circle (hRH : RiemannHypothesis)
    {s₀ : ℂ} (hzeta : riemannZeta s₀ = 0)
    (hnotriv : ¬∃ n : ℕ, s₀ = -2 * ((n : ℂ) + 1)) (hne1 : s₀ ≠ 1)
    {z : ℂ} (hz1 : z + 1 ≠ 0)
    (hroot : (cayleyToHalfPlane z - s₀) * (cayleyToHalfPlane z - star s₀) = 0) :
    ‖z‖ = 1 := by
  have hs₀_re : s₀.re = 1 / 2 := hRH s₀ hzeta hnotriv hne1
  rcases mul_eq_zero.mp hroot with h1 | h2
  · have hre := congrArg Complex.re (sub_eq_zero.mp h1)
    rw [hs₀_re] at hre
    exact (cayleyToHalfPlane_norm_eq_iff hz1).mpr hre
  · have hre := congrArg Complex.re (sub_eq_zero.mp h2)
    have hstar : (star s₀).re = 1 / 2 := by
      simpa [Complex.star_def, Complex.conj_re] using hs₀_re
    rw [hstar] at hre
    exact (cayleyToHalfPlane_norm_eq_iff hz1).mpr hre

end CayleyCriticalCircleAndConvergenceSocket

section LehmerCoalescenceAndJordanCell

def transferMatrix (z₁ z₂ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z₁, 1; 0, z₂]

def jordanNilpotent2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

def jordanNilpotent2Lower : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 1, 0]

theorem jordanNilpotent2_noncomm_witness :
    jordanNilpotent2 * jordanNilpotent2Lower ≠
      jordanNilpotent2Lower * jordanNilpotent2 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [jordanNilpotent2, jordanNilpotent2Lower, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem jordanNilpotent2_sq : jordanNilpotent2 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two]

theorem lehmer_distinct_diagonalizable {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, z₂ - z₁]
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -(z₂ - z₁)⁻¹; 0, (z₂ - z₁)⁻¹]
    Pinv * P = 1 ∧ Pinv * transferMatrix z₁ z₂ * P = Matrix.diagonal ![z₁, z₂] := by
  intro P Pinv
  have hsub : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(inv_mul_cancel₀ hsub)
    · exact inv_mul_cancel₀ hsub
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, transferMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -z₂ * (mul_inv_cancel₀ hsub)
    · linear_combination z₂ * (inv_mul_cancel₀ hsub)

theorem lehmer_coalescence_jordan_cell (zc : ℂ) :
    transferMatrix zc zc = zc • (1 : Matrix (Fin 2) (Fin 2) ℂ) + jordanNilpotent2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transferMatrix, jordanNilpotent2]

theorem lehmer_coalescence_unipotent_flow (t : ℝ) :
    NormedSpace.exp (t • jordanNilpotent2) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • jordanNilpotent2 := by
  have hnil : jordanNilpotent2 * jordanNilpotent2 = 0 := by
    rw [← sq]; exact jordanNilpotent2_sq
  have hpow2 : (t • jordanNilpotent2) ^ 2 = 0 := by
    rw [sq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hnil, smul_zero, smul_zero]
  have hpow_ge : ∀ k : ℕ, (t • jordanNilpotent2) ^ (k + 2) = 0 := by
    intro k; rw [pow_add, hpow2, mul_zero]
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
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
  simpa using congrArg (fun x => 1 + t • jordanNilpotent2 + x) htail

end LehmerCoalescenceAndJordanCell

section GeneralAsanoRuelleFullReduction

theorem asano_ruelle_arbitrary_set_contraction (K : Set ℂ)
    (A B C D : ℂ) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, u ∉ K → v ∉ K → A + B * u + C * v + D * u * v ≠ 0)
    {z : ℂ} (hz : A + D * z = 0) :
    ∃ k₁ ∈ K, ∃ k₂ ∈ K, z = -(k₁ * k₂) := by
  let P : Polynomial ℂ :=
    Polynomial.C D * Polynomial.X ^ 2 + Polynomial.C (B + C) * Polynomial.X + Polynomial.C A
  have hP_deg_pos : 0 < P.natDegree := by
    have hcoeff2 : P.coeff 2 = D := by simp [P, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    exact lt_of_lt_of_le (by decide : 0 < 2)
      (Polynomial.le_natDegree_of_ne_zero (by rwa [hcoeff2]))
  have hP_deg_ne : P.degree ≠ 0 :=
    ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp hP_deg_pos)
  obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root P hP_deg_ne
  have hr₁_eq : D * r₁ ^ 2 + (B + C) * r₁ + A = 0 := by
    simpa [P, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hr₁
  let r₂ : ℂ := -(B + C) / D - r₁
  have hr₂_eq : D * r₂ ^ 2 + (B + C) * r₂ + A = 0 := by
    dsimp [r₂]
    have hmul : D * (-(B + C) / D - r₁) = -(B + C) - D * r₁ := by
      rw [mul_sub, mul_div_cancel₀ _ hD]
    have hsq : D * (-(B + C) / D - r₁) ^ 2 =
        (-(B + C) - D * r₁) * (-(B + C) / D - r₁) := by
      rw [sq, ← mul_assoc, hmul]
    calc D * (-(B + C) / D - r₁) ^ 2 + (B + C) * (-(B + C) / D - r₁) + A
        = ((-(B + C) - D * r₁) + (B + C)) * (-(B + C) / D - r₁) + A := by
            rw [hsq]; ring
      _ = -(r₁ * (D * (-(B + C) / D - r₁))) + A := by ring
      _ = -(r₁ * (-(B + C) - D * r₁)) + A := by rw [hmul]
      _ = D * r₁ ^ 2 + (B + C) * r₁ + A := by ring
      _ = 0 := hr₁_eq
  have hprod : z = -(r₁ * r₂) := by
    dsimp [r₂]
    have hmul : D * z = -(D * (r₁ * (-(B + C) / D - r₁))) := by
      have h1 : D * (-(B + C) / D - r₁) = -(B + C) - D * r₁ := by
        rw [mul_sub, mul_div_cancel₀ _ hD]
      rw [mul_left_comm, h1]
      linear_combination hz - hr₁_eq
    exact mul_left_cancel₀ hD (by linear_combination hmul)
  have hr₁K : r₁ ∈ K := by
    by_contra hr₁n
    apply hzero r₁ r₁ hr₁n hr₁n
    linear_combination hr₁_eq
  have hr₂K : r₂ ∈ K := by
    by_contra hr₂n
    apply hzero r₂ r₂ hr₂n hr₂n
    linear_combination hr₂_eq
  exact ⟨r₁, hr₁K, r₂, hr₂K, hprod⟩

theorem asano_ruelle_exterior_disks {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (A B C D : ℂ) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, R₁ < ‖u‖ → R₂ < ‖v‖ → A + B * u + C * v + D * u * v ≠ 0)
    {z : ℂ} (hz : A + D * z = 0) :
    ‖z‖ ≤ R₁ * R₂ := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₂.ne'
  let D' : ℂ := D * (R₁ : ℂ) * (R₂ : ℂ)
  have hD' : D' ≠ 0 := mul_ne_zero (mul_ne_zero hD hR₁C) hR₂C
  let z' : ℂ := z / ((R₁ : ℂ) * (R₂ : ℂ))
  have hz' : A + D' * z' = 0 := by
    dsimp [D', z']
    field_simp [hR₁C, hR₂C]
    exact hz
  have hzero' : ∀ u' v' : ℂ, u' ∉ {w : ℂ | ‖w‖ ≤ 1} → v' ∉ {w : ℂ | ‖w‖ ≤ 1} →
      A + (B * (R₁ : ℂ)) * u' + (C * (R₂ : ℂ)) * v' + D' * u' * v' ≠ 0 := by
    intro u' v' hu' hv'
    simp only [Set.mem_ofPred_eq, not_le] at hu' hv'
    have hu : R₁ < ‖(R₁ : ℂ) * u'‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁]
      nlinarith
    have hv : R₂ < ‖(R₂ : ℂ) * v'‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₂]
      nlinarith
    have h := hzero ((R₁ : ℂ) * u') ((R₂ : ℂ) * v') hu hv
    convert h using 1
    dsimp [D']
    ring
  obtain ⟨k₁, hk₁, k₂, hk₂, hzk⟩ :=
    asano_ruelle_arbitrary_set_contraction {w : ℂ | ‖w‖ ≤ 1}
      A (B * (R₁ : ℂ)) (C * (R₂ : ℂ)) D' hD' hzero' hz'
  simp only [Set.mem_ofPred_eq] at hk₁ hk₂
  have hz'_norm : ‖z'‖ ≤ 1 := by
    rw [hzk, norm_neg, norm_mul]
    nlinarith [norm_nonneg k₁, norm_nonneg k₂]
  have hz_eq : z = z' * ((R₁ : ℂ) * (R₂ : ℂ)) := by
    dsimp [z']
    field_simp [hR₁C, hR₂C]
  rw [hz_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR₁, abs_of_pos hR₂]
  calc ‖z'‖ * (R₁ * R₂) ≤ 1 * (R₁ * R₂) := mul_le_mul_of_nonneg_right hz'_norm (by positivity)
    _ = R₁ * R₂ := one_mul _

theorem asano_ruelle_interior_disks {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (A B C D : ℂ) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, ‖u‖ < R₁ → ‖v‖ < R₂ → A + B * u + C * v + D * u * v ≠ 0)
    {z : ℂ} (hz : A + D * z = 0) :
    R₁ * R₂ ≤ ‖z‖ := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₂.ne'
  let D' : ℂ := D * (R₁ : ℂ) * (R₂ : ℂ)
  have hD' : D' ≠ 0 := mul_ne_zero (mul_ne_zero hD hR₁C) hR₂C
  let z' : ℂ := z / ((R₁ : ℂ) * (R₂ : ℂ))
  have hz' : A + D' * z' = 0 := by
    dsimp [D', z']
    field_simp [hR₁C, hR₂C]
    exact hz
  have hzero' : ∀ u' v' : ℂ, u' ∉ {w : ℂ | 1 ≤ ‖w‖} → v' ∉ {w : ℂ | 1 ≤ ‖w‖} →
      A + (B * (R₁ : ℂ)) * u' + (C * (R₂ : ℂ)) * v' + D' * u' * v' ≠ 0 := by
    intro u' v' hu' hv'
    simp only [Set.mem_ofPred_eq, not_le] at hu' hv'
    have hu : ‖(R₁ : ℂ) * u'‖ < R₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₁]
      nlinarith
    have hv : ‖(R₂ : ℂ) * v'‖ < R₂ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₂]
      nlinarith
    have h := hzero ((R₁ : ℂ) * u') ((R₂ : ℂ) * v') hu hv
    convert h using 1
    dsimp [D']
    ring
  obtain ⟨k₁, hk₁, k₂, hk₂, hzk⟩ :=
    asano_ruelle_arbitrary_set_contraction {w : ℂ | 1 ≤ ‖w‖}
      A (B * (R₁ : ℂ)) (C * (R₂ : ℂ)) D' hD' hzero' hz'
  simp only [Set.mem_ofPred_eq] at hk₁ hk₂
  have hz'_norm : 1 ≤ ‖z'‖ := by
    rw [hzk, norm_neg, norm_mul]
    nlinarith [norm_nonneg k₁, norm_nonneg k₂]
  have hz_eq : z = z' * ((R₁ : ℂ) * (R₂ : ℂ)) := by
    dsimp [z']
    field_simp [hR₁C, hR₂C]
  rw [hz_eq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR₁, abs_of_pos hR₂]
  calc R₁ * R₂ = 1 * (R₁ * R₂) := (one_mul _).symm
    _ ≤ ‖z'‖ * (R₁ * R₂) := mul_le_mul_of_nonneg_right hz'_norm (by positivity)

end GeneralAsanoRuelleFullReduction

end PrimeLeeYangRHAndAsanoBridge
