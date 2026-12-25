/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace QCDVacuum

open Matrix

private theorem smul_real_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A : Matrix m n ℂ) : (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp [Matrix.conjTranspose_apply, Complex.real_smul]

section ChiralSymmetryAndCondensate

def chiralFlavourAction {nf : ℕ} (L R : Matrix.unitaryGroup (Fin nf) ℂ)
    (S : Matrix (Fin nf) (Fin nf) ℂ) : Matrix (Fin nf) (Fin nf) ℂ :=
  L.1 * S * R.1ᴴ

def chiralCondensate {nf : ℕ} (S : Matrix (Fin nf) (Fin nf) ℂ) : ℂ :=
  S.trace

theorem chiralCondensate_vector_invariant {nf : ℕ} (U : Matrix.unitaryGroup (Fin nf) ℂ)
    (S : Matrix (Fin nf) (Fin nf) ℂ) :
    chiralCondensate (chiralFlavourAction U U S) = chiralCondensate S := by
  have hU : U.1ᴴ * U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  unfold chiralCondensate chiralFlavourAction
  calc (U.1 * S * U.1ᴴ).trace
      = (S * U.1ᴴ * U.1).trace := by
          rw [Matrix.mul_assoc U.1 S U.1ᴴ, Matrix.trace_mul_comm]
    _ = (S * (U.1ᴴ * U.1)).trace := by simp only [Matrix.mul_assoc]
    _ = (S * 1).trace := by rw [hU]
    _ = S.trace := by rw [Matrix.mul_one]

theorem chiralVacuumStabilizer {nf : ℕ} (L R : Matrix.unitaryGroup (Fin nf) ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    chiralFlavourAction L R (c • (1 : Matrix (Fin nf) (Fin nf) ℂ)) = c • 1 ↔ L = R := by
  have hR : R.1ᴴ * R.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp R.2
  constructor
  · intro hstab
    have hsmul : c • (L.1 * R.1ᴴ) = c • (1 : Matrix (Fin nf) (Fin nf) ℂ) := by
      simpa [chiralFlavourAction, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one] using hstab
    have hLRinv : L.1 * R.1ᴴ = 1 := by
      have hinv := congrArg (fun M : Matrix (Fin nf) (Fin nf) ℂ => c⁻¹ • M) hsmul
      simpa [smul_smul, inv_mul_cancel₀ hc, one_smul] using hinv
    apply Subtype.ext
    calc L.1 = L.1 * (R.1ᴴ * R.1) := by rw [hR, Matrix.mul_one]
      _ = (L.1 * R.1ᴴ) * R.1 := by rw [Matrix.mul_assoc]
      _ = 1 * R.1 := by rw [hLRinv]
      _ = R.1 := Matrix.one_mul _
  · intro hLR
    subst hLR
    have hL : L.1 * L.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp L.2
    calc chiralFlavourAction L L (c • 1)
        = c • (L.1 * L.1ᴴ) := by
            simp [chiralFlavourAction, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      _ = c • 1 := by rw [hL]

def GellMannOakesRenner (fPi mPiSq mqSum qbarq : ℝ) : Prop :=
  fPi ^ 2 * mPiSq = -(mqSum * qbarq)

theorem gmor_chiral_limit {fPi mPiSq qbarq : ℝ} (hf : fPi ≠ 0)
    (hgmor : GellMannOakesRenner fPi mPiSq 0 qbarq) : mPiSq = 0 := by
  have hmul : fPi ^ 2 * mPiSq = 0 := by
    simpa [GellMannOakesRenner] using hgmor
  exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hf)

theorem gmor_pseudoGoldstone_pos {fPi mPiSq mqSum qbarq : ℝ}
    (hf : 0 < fPi) (hmq : 0 < mqSum) (hcond : qbarq < 0)
    (hgmor : GellMannOakesRenner fPi mPiSq mqSum qbarq) : 0 < mPiSq := by
  unfold GellMannOakesRenner at hgmor
  have hpos : 0 < fPi ^ 2 * mPiSq := by
    have hneg : 0 < -(mqSum * qbarq) := neg_pos.mpr (mul_neg_of_pos_of_neg hmq hcond)
    linarith
  have hf2 : 0 < fPi ^ 2 := sq_pos_of_pos hf
  exact (mul_pos_iff_of_pos_left hf2).mp hpos

def GoldbergerTreiman (gPiNN fPi gA mN : ℝ) : Prop :=
  gPiNN * fPi = gA * mN

theorem goldbergerTreiman_coupling {gPiNN fPi gA mN : ℝ} (hf : fPi ≠ 0)
    (hgt : GoldbergerTreiman gPiNN fPi gA mN) :
    gPiNN = gA * mN / fPi :=
  eq_div_of_mul_eq hf hgt

def wittenVenezianoMassSq (nf : ℕ) (fPi mEta8Sq chiTop : ℝ) : ℝ :=
  mEta8Sq + (2 * (nf : ℝ) / fPi ^ 2) * chiTop

theorem wittenVeneziano_strict_splitting {nf : ℕ} (hnf : 0 < nf)
    {fPi : ℝ} (hf : 0 < fPi) (mEta8Sq : ℝ) {chiTop : ℝ} (hchi : 0 < chiTop) :
    mEta8Sq < wittenVenezianoMassSq nf fPi mEta8Sq chiTop := by
  unfold wittenVenezianoMassSq
  have hnfR : (0 : ℝ) < (nf : ℝ) := Nat.cast_pos.mpr hnf
  have hgap : 0 < (2 * (nf : ℝ) / fPi ^ 2) * chiTop :=
    mul_pos (div_pos (mul_pos two_pos hnfR) (sq_pos_of_pos hf)) hchi
  linarith

end ChiralSymmetryAndCondensate

section SavvidyVacuumAndGluonCondensate

def savvidyBetaCoeff (Nc Nf : ℕ) : ℝ :=
  (11 * (Nc : ℝ) - 2 * (Nf : ℝ)) / (48 * Real.pi ^ 2)

theorem savvidyBetaCoeff_asymptotic_freedom {Nf : ℕ} (hNf : Nf ≤ 16) :
    0 < savvidyBetaCoeff 3 Nf := by
  unfold savvidyBetaCoeff
  have hNfR : (Nf : ℝ) ≤ 16 := by exact_mod_cast hNf
  have hnum : 0 < 11 * (3 : ℝ) - 2 * (Nf : ℝ) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 48 * Real.pi ^ 2 := by positivity
  exact div_pos hnum hden

def savvidyPotential (c Λ B : ℝ) : ℝ :=
  B ^ 2 / 2 + c * B ^ 2 * Real.log (B / Λ ^ 2)

def savvidyCriticalField (c Λ : ℝ) : ℝ :=
  Λ ^ 2 * Real.exp (-(1 + c) / (2 * c))

theorem savvidyCriticalField_pos (c : ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    0 < savvidyCriticalField c Λ := by
  unfold savvidyCriticalField
  exact mul_pos (sq_pos_of_ne_zero hΛ) (Real.exp_pos _)

theorem savvidyPotential_hasDerivAt (c : ℝ) {Λ B : ℝ} (hΛ : Λ ≠ 0) (hB : 0 < B) :
    HasDerivAt (savvidyPotential c Λ)
      (B * (1 + c + 2 * c * Real.log (B / Λ ^ 2))) B := by
  have hB2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * B) B := by
    simpa using hasDerivAt_pow 2 B
  have hdiv : HasDerivAt (fun x : ℝ => x / Λ ^ 2) (1 / Λ ^ 2) B :=
    (hasDerivAt_id B).div_const (Λ ^ 2)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / Λ ^ 2)) ((1 / Λ ^ 2) / (B / Λ ^ 2)) B :=
    hdiv.log (div_ne_zero hB.ne' (pow_ne_zero 2 hΛ))
  have htot := (hB2.div_const 2).add ((hB2.const_mul c).mul hlog)
  convert htot using 1
  · funext x
    unfold savvidyPotential
    rfl
  · field_simp [hB.ne', hΛ]
    ring

theorem savvidyPotential_deriv_zero_at_critical {c Λ : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) :
    let Bstar := savvidyCriticalField c Λ
    Bstar * (1 + c + 2 * c * Real.log (Bstar / Λ ^ 2)) = 0 := by
  intro Bstar
  have hdiv : Bstar / Λ ^ 2 = Real.exp (-(1 + c) / (2 * c)) := by
    dsimp [Bstar, savvidyCriticalField]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hΛ)
  rw [hdiv, Real.log_exp]
  field_simp [hc]
  ring

theorem savvidyPotential_secondDeriv_at_critical {c Λ : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) :
    let Bstar := savvidyCriticalField c Λ
    HasDerivAt (fun B => B * (1 + c + 2 * c * Real.log (B / Λ ^ 2))) (2 * c) Bstar := by
  intro Bstar
  have hBstar : 0 < Bstar := savvidyCriticalField_pos c hΛ
  have hdiv : HasDerivAt (fun x : ℝ => x / Λ ^ 2) (1 / Λ ^ 2) Bstar :=
    (hasDerivAt_id Bstar).div_const (Λ ^ 2)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x / Λ ^ 2))
      ((1 / Λ ^ 2) / (Bstar / Λ ^ 2)) Bstar :=
    hdiv.log (div_ne_zero hBstar.ne' (pow_ne_zero 2 hΛ))
  have hfac : HasDerivAt (fun x : ℝ => 1 + c + 2 * c * Real.log (x / Λ ^ 2))
      (2 * c * ((1 / Λ ^ 2) / (Bstar / Λ ^ 2))) Bstar :=
    (hlog.const_mul (2 * c)).const_add (1 + c)
  have hprod := (hasDerivAt_id Bstar).mul hfac
  have hzero : 1 + c + 2 * c * Real.log (Bstar / Λ ^ 2) = 0 := by
    have hz := savvidyPotential_deriv_zero_at_critical hc hΛ
    exact (mul_eq_zero.mp hz).resolve_left hBstar.ne'
  convert hprod using 1
  · funext B; rfl
  · rw [hzero, one_mul, zero_add]
    dsimp [id]
    field_simp [hBstar.ne', hΛ]

theorem savvidyPotential_at_critical {c Λ : ℝ} (hc : c ≠ 0) (hΛ : Λ ≠ 0) :
    let Bstar := savvidyCriticalField c Λ
    savvidyPotential c Λ Bstar = -(c / 2) * Bstar ^ 2 := by
  intro Bstar
  have hdiv : Bstar / Λ ^ 2 = Real.exp (-(1 + c) / (2 * c)) := by
    dsimp [Bstar, savvidyCriticalField]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hΛ)
  unfold savvidyPotential
  rw [hdiv, Real.log_exp]
  field_simp [hc]
  ring

theorem savvidyPotential_at_critical_neg {c Λ : ℝ} (hc : 0 < c) (hΛ : Λ ≠ 0) :
    savvidyPotential c Λ (savvidyCriticalField c Λ) < 0 := by
  rw [savvidyPotential_at_critical hc.ne' hΛ]
  have hB : 0 < savvidyCriticalField c Λ := savvidyCriticalField_pos c hΛ
  nlinarith [sq_pos_of_pos hB]

theorem savvidyPotential_global_min {c Λ B : ℝ}
    (hc : 0 < c) (hΛ : Λ ≠ 0) (hB : 0 < B) :
    let Bstar := savvidyCriticalField c Λ
    savvidyPotential c Λ Bstar ≤ savvidyPotential c Λ B ∧
      (savvidyPotential c Λ B = savvidyPotential c Λ Bstar ↔ B = Bstar) := by
  intro Bstar
  have hBstar : 0 < Bstar := savvidyCriticalField_pos c hΛ
  have hΛ2 : Λ ^ 2 ≠ 0 := pow_ne_zero 2 hΛ
  let u : ℝ := (B / Bstar) ^ 2
  have hr : 0 < B / Bstar := div_pos hB hBstar
  have hu : 0 < u := sq_pos_of_pos hr
  have hstar_div : Bstar / Λ ^ 2 = Real.exp (-(1 + c) / (2 * c)) := by
    dsimp [Bstar, savvidyCriticalField]
    exact mul_div_cancel_left₀ _ hΛ2
  have hlog_star : Real.log (Bstar / Λ ^ 2) = -(1 + c) / (2 * c) := by
    rw [hstar_div, Real.log_exp]
  have hlog_u : Real.log u = 2 * Real.log (B / Bstar) := by
    dsimp [u]
    rw [sq, Real.log_mul hr.ne' hr.ne']
    ring
  have hlog_B : Real.log (B / Λ ^ 2) = Real.log u / 2 - (1 + c) / (2 * c) := by
    have hsplit : B / Λ ^ 2 = (B / Bstar) * (Bstar / Λ ^ 2) := by
      field_simp [hBstar.ne']
    rw [hsplit, Real.log_mul hr.ne' (div_pos hBstar (sq_pos_of_ne_zero hΛ)).ne',
      hlog_star, hlog_u]
    ring
  have hB2 : B ^ 2 = u * Bstar ^ 2 := by
    dsimp [u]
    field_simp [hBstar.ne']
  have hdiff : savvidyPotential c Λ B - savvidyPotential c Λ Bstar =
      (c / 2) * Bstar ^ 2 * (u * (Real.log u - 1) + 1) := by
    rw [savvidyPotential_at_critical hc.ne' hΛ]
    unfold savvidyPotential
    rw [hlog_B, hB2]
    field_simp [hc.ne']
    ring
  have hcore_le : 0 ≤ u * (Real.log u - 1) + 1 := by
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hu.le
    rw [mul_sub, mul_one, mul_inv_cancel₀ hu.ne'] at hmul
    linarith
  have hfac : 0 < (c / 2) * Bstar ^ 2 := by positivity
  have hle_pot : savvidyPotential c Λ Bstar ≤ savvidyPotential c Λ B := by
    linarith [mul_nonneg hfac.le hcore_le]
  refine ⟨hle_pot, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hr_ne : B / Bstar ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hBstar.ne').mp h1)
    have hu_ne : u ≠ 1 := by
      dsimp [u]
      intro h1
      have hfac1 : (B / Bstar - 1) * (B / Bstar + 1) = 0 := by linarith
      have hpos1 : B / Bstar + 1 ≠ 0 := by linarith
      exact hr_ne (sub_eq_zero.mp ((mul_eq_zero.mp hfac1).resolve_right hpos1))
    have hinv_ne : u⁻¹ ≠ 1 := fun h1 => hu_ne (inv_eq_one.mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hu) hinv_ne
    rw [Real.log_inv] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hu
    rw [mul_sub, mul_one, mul_inv_cancel₀ hu.ne'] at hmul
    have hcore_lt : 0 < u * (Real.log u - 1) + 1 := by linarith
    have hstrict : 0 < savvidyPotential c Λ B - savvidyPotential c Λ Bstar := by
      rw [hdiff]
      exact mul_pos hfac hcore_lt
    linarith
  · intro hBB
    subst hBB
    rfl

theorem savvidy_qcd_vacuum_instability {Nf : ℕ} (hNf : Nf ≤ 16)
    {g Λ B : ℝ} (hg : g ≠ 0) (hΛ : Λ ≠ 0) (hB : 0 < B) :
    let c := (g ^ 2 / 2) * savvidyBetaCoeff 3 Nf
    let Bstar := savvidyCriticalField c Λ
    savvidyPotential c Λ Bstar < 0 ∧ savvidyPotential c Λ Bstar ≤ savvidyPotential c Λ B := by
  intro c Bstar
  have hbeta : 0 < savvidyBetaCoeff 3 Nf := savvidyBetaCoeff_asymptotic_freedom hNf
  have hc : 0 < c := mul_pos (div_pos (sq_pos_of_ne_zero hg) (by norm_num)) hbeta
  exact ⟨savvidyPotential_at_critical_neg hc hΛ, (savvidyPotential_global_min hc hΛ hB).1⟩

end SavvidyVacuumAndGluonCondensate

section DualSuperconductorAndConfinement

def bagEnergy (α Bbag R : ℝ) : ℝ :=
  α / R + (4 / 3 : ℝ) * Real.pi * Bbag * R ^ 3

theorem bagEnergy_minimum {α Bbag R Rstar : ℝ}
    (hB : 0 < Bbag) (hR : 0 < R) (hRstar : 0 < Rstar)
    (hstar : Rstar ^ 4 = α / (4 * Real.pi * Bbag)) :
    bagEnergy α Bbag Rstar ≤ bagEnergy α Bbag R ∧
      (bagEnergy α Bbag R = bagEnergy α Bbag Rstar ↔ R = Rstar) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hden : 4 * Real.pi * Bbag ≠ 0 := by positivity
  have hαeq : α = 4 * Real.pi * Bbag * Rstar ^ 4 := by
    field_simp [hden] at hstar
    linarith
  have hdiff : bagEnergy α Bbag R - bagEnergy α Bbag Rstar =
      (4 / 3 : ℝ) * Real.pi * Bbag / R *
        (R - Rstar) ^ 2 * (R ^ 2 + 2 * R * Rstar + 3 * Rstar ^ 2) := by
    unfold bagEnergy
    rw [hαeq]
    field_simp [hR.ne', hRstar.ne']
    ring
  have hfac : 0 < (4 / 3 : ℝ) * Real.pi * Bbag / R * (R ^ 2 + 2 * R * Rstar + 3 * Rstar ^ 2) :=
    mul_pos (div_pos (mul_pos (mul_pos (by norm_num) hpi) hB) hR) (by positivity)
  have hnonneg : 0 ≤ bagEnergy α Bbag R - bagEnergy α Bbag Rstar := by
    rw [hdiff]
    have h1 : 0 ≤ (4 / 3 : ℝ) * Real.pi * Bbag / R * (R - Rstar) ^ 2 := by positivity
    have h2 : 0 ≤ R ^ 2 + 2 * R * Rstar + 3 * Rstar ^ 2 := by positivity
    exact mul_nonneg h1 h2
  constructor
  · linarith
  · constructor
    · intro heq
      have h0 : bagEnergy α Bbag R - bagEnergy α Bbag Rstar = 0 := sub_eq_zero.mpr heq
      rw [hdiff] at h0
      have hmul : (R - Rstar) ^ 2 *
          ((4 / 3 : ℝ) * Real.pi * Bbag / R * (R ^ 2 + 2 * R * Rstar + 3 * Rstar ^ 2)) = 0 := by
        linarith
      have hsq : (R - Rstar) ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hfac.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hRR
      subst hRR
      rfl

def stringPotential (σ r : ℝ) : ℝ :=
  σ * r

def stringBreakingDistance (mq σ : ℝ) : ℝ :=
  2 * mq / σ

theorem stringBreaking_threshold {mq σ : ℝ} (hσ : σ ≠ 0) :
    stringPotential σ (stringBreakingDistance mq σ) = 2 * mq := by
  unfold stringPotential stringBreakingDistance
  exact mul_div_cancel₀ _ hσ

def suN (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hA.1, hB.1, neg_add]
    · rw [Matrix.trace_add, hA.2, hB.2, add_zero]
  smul_mem' r A hA := by
    refine ⟨?_, ?_⟩
    · rw [smul_real_conjTranspose, hA.1, smul_neg]
    · rw [Matrix.trace_smul, hA.2, smul_zero]

def gluonInner {n : ℕ} (A B : suN n) : ℝ :=
  -(A.1 * B.1).trace.re

theorem gluonInner_symm {n : ℕ} (A B : suN n) : gluonInner A B = gluonInner B A := by
  rw [gluonInner, gluonInner, Matrix.trace_mul_comm]

theorem gluonInner_add_left {n : ℕ} (A₁ A₂ B : suN n) :
    gluonInner (A₁ + A₂) B = gluonInner A₁ B + gluonInner A₂ B := by
  simp [gluonInner, add_mul, Matrix.trace_add, Complex.add_re]
  ring

theorem gluonInner_add_right {n : ℕ} (A B₁ B₂ : suN n) :
    gluonInner A (B₁ + B₂) = gluonInner A B₁ + gluonInner A B₂ := by
  rw [gluonInner_symm, gluonInner_add_left, gluonInner_symm B₁, gluonInner_symm B₂]

theorem gluonInner_smul_left {n : ℕ} (r : ℝ) (A B : suN n) :
    gluonInner (r • A) B = r * gluonInner A B := by
  simp [gluonInner, Matrix.trace_smul, Complex.real_smul]

theorem gluonInner_smul_right {n : ℕ} (r : ℝ) (A B : suN n) :
    gluonInner A (r • B) = r * gluonInner A B := by
  rw [gluonInner_symm, gluonInner_smul_left, gluonInner_symm]

theorem gluonInner_neg_left {n : ℕ} (A B : suN n) :
    gluonInner (-A) B = -gluonInner A B := by
  have h : -A = (-1 : ℝ) • A := (neg_one_smul ℝ A).symm
  rw [h, gluonInner_smul_left]
  ring

theorem gluonInner_neg_right {n : ℕ} (A B : suN n) :
    gluonInner A (-B) = -gluonInner A B := by
  have h : -B = (-1 : ℝ) • B := (neg_one_smul ℝ B).symm
  rw [h, gluonInner_smul_right]
  ring

@[simp]
theorem gluonInner_zero_left {n : ℕ} (B : suN n) : gluonInner 0 B = 0 := by
  simp [gluonInner]

@[simp]
theorem gluonInner_zero_right {n : ℕ} (A : suN n) : gluonInner A 0 = 0 := by
  simp [gluonInner]

theorem gluonInner_self_eq_sum_normSq {n : ℕ} (A : suN n) :
    gluonInner A A = ∑ i : Fin n, ∑ j : Fin n, Complex.normSq (A.1 i j) := by
  have hneg : -(A.1 * A.1) = A.1ᴴ * A.1 := by rw [A.2.1, neg_mul]
  rw [gluonInner, ← Complex.neg_re, ← Matrix.trace_neg, hneg]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem gluonInner_self_nonneg {n : ℕ} (A : suN n) : 0 ≤ gluonInner A A := by
  rw [gluonInner_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

def IsTwoForm {E : Type*} [AddCommGroup E] (F : Fin 4 → Fin 4 → E) : Prop :=
  ∀ μ ν : Fin 4, F ν μ = -F μ ν

private theorem twoForm_diag_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Fin 4 → Fin 4 → E} (hF : IsTwoForm F) (μ : Fin 4) : F μ μ = 0 := by
  have h := hF μ μ
  have h2 : (2 : ℝ) • F μ μ = 0 := by
    rw [two_smul]
    calc F μ μ + F μ μ = F μ μ + (-F μ μ) := by nth_rw 2 [h]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

def hodgeStarEuc {E : Type*} [AddCommGroup E] (F : Fin 4 → Fin 4 → E) (μ ν : Fin 4) : E :=
  match μ, ν with
  | 0, 1 => F 2 3
  | 1, 0 => -(F 2 3)
  | 2, 3 => F 0 1
  | 3, 2 => -(F 0 1)
  | 0, 2 => F 3 1
  | 2, 0 => -(F 3 1)
  | 3, 1 => F 0 2
  | 1, 3 => -(F 0 2)
  | 0, 3 => F 1 2
  | 3, 0 => -(F 1 2)
  | 1, 2 => F 0 3
  | 2, 1 => -(F 0 3)
  | _, _ => 0

theorem hodgeStarEuc_isTwoForm {E : Type*} [AddCommGroup E] (F : Fin 4 → Fin 4 → E) :
    IsTwoForm (hodgeStarEuc F) := by
  intro μ ν
  fin_cases μ <;> fin_cases ν <;> simp [hodgeStarEuc]

theorem hodgeStarEuc_involutive {E : Type*} [AddCommGroup E] [Module ℝ E]
    {F : Fin 4 → Fin 4 → E} (hF : IsTwoForm F) :
    hodgeStarEuc (hodgeStarEuc F) = F := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [hodgeStarEuc, twoForm_diag_zero hF, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 2 3, hF 3 1]

def twoFormInner {n : ℕ} (F G : Fin 4 → Fin 4 → suN n) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gluonInner (F μ ν) (G μ ν)

theorem twoFormInner_symm {n : ℕ} (F G : Fin 4 → Fin 4 → suN n) :
    twoFormInner F G = twoFormInner G F := by
  simp only [twoFormInner]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => gluonInner_symm _ _

theorem twoFormInner_nonneg {n : ℕ} (F : Fin 4 → Fin 4 → suN n) : 0 ≤ twoFormInner F F :=
  Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => gluonInner_self_nonneg (F μ ν)

theorem hodgeStarEuc_symmetric {n : ℕ} {F G : Fin 4 → Fin 4 → suN n}
    (hF : IsTwoForm F) (hG : IsTwoForm G) :
    twoFormInner (hodgeStarEuc F) G = twoFormInner F (hodgeStarEuc G) := by
  simp only [twoFormInner, Fin.sum_univ_four, hodgeStarEuc]
  have hF0 : ∀ μ, F μ μ = 0 := twoForm_diag_zero hF
  have hG0 : ∀ μ, G μ μ = 0 := twoForm_diag_zero hG
  simp only [hF0, hG0, gluonInner_zero_right, zero_add, add_zero,
    gluonInner_neg_left, gluonInner_neg_right, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 2 3, hF 3 1,
    hG 0 1, hG 0 2, hG 0 3, hG 1 2, hG 2 3, hG 3 1, neg_neg]
  ring

def selfDualEuc {n : ℕ} (F : Fin 4 → Fin 4 → suN n) : Fin 4 → Fin 4 → suN n :=
  fun μ ν => (1 / 2 : ℝ) • (F μ ν + hodgeStarEuc F μ ν)

def antiSelfDualEuc {n : ℕ} (F : Fin 4 → Fin 4 → suN n) : Fin 4 → Fin 4 → suN n :=
  fun μ ν => (1 / 2 : ℝ) • (F μ ν - hodgeStarEuc F μ ν)

theorem selfDual_antiSelfDual_sum {n : ℕ} (F : Fin 4 → Fin 4 → suN n) :
    (fun μ ν => selfDualEuc F μ ν + antiSelfDualEuc F μ ν) = F := by
  ext μ ν i j
  simp [selfDualEuc, antiSelfDualEuc]
  ring

theorem selfDual_antiSelfDual_ortho {n : ℕ} {F : Fin 4 → Fin 4 → suN n} (hF : IsTwoForm F) :
    twoFormInner (selfDualEuc F) (antiSelfDualEuc F) = 0 := by
  have hss : twoFormInner (hodgeStarEuc F) (hodgeStarEuc F) = twoFormInner F F := by
    rw [hodgeStarEuc_symmetric hF (hodgeStarEuc_isTwoForm F), hodgeStarEuc_involutive hF]
  have hterm : ∀ μ ν : Fin 4,
      gluonInner (selfDualEuc F μ ν) (antiSelfDualEuc F μ ν) =
        (1 / 4 : ℝ) * (gluonInner (F μ ν) (F μ ν) -
          gluonInner (hodgeStarEuc F μ ν) (hodgeStarEuc F μ ν)) := by
    intro μ ν
    dsimp [selfDualEuc, antiSelfDualEuc]
    rw [gluonInner_smul_left, gluonInner_smul_right, gluonInner_add_left,
      sub_eq_add_neg, gluonInner_add_right, gluonInner_add_right,
      gluonInner_neg_right, gluonInner_neg_right,
      gluonInner_symm (hodgeStarEuc F μ ν) (F μ ν)]
    ring
  simp only [twoFormInner]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  change (1 / 4 : ℝ) * (twoFormInner F F - twoFormInner (hodgeStarEuc F) (hodgeStarEuc F)) = 0
  rw [hss, sub_self, mul_zero]

theorem yangMillsAction_selfDual_split {n : ℕ} {F : Fin 4 → Fin 4 → suN n} (hF : IsTwoForm F) :
    twoFormInner F F =
      twoFormInner (selfDualEuc F) (selfDualEuc F) +
        twoFormInner (antiSelfDualEuc F) (antiSelfDualEuc F) := by
  have hsum : ∀ μ ν, F μ ν = selfDualEuc F μ ν + antiSelfDualEuc F μ ν := fun μ ν =>
    (congrFun (congrFun (selfDual_antiSelfDual_sum F) μ) ν).symm
  have hexp : twoFormInner F F =
      twoFormInner (selfDualEuc F) (selfDualEuc F) +
        2 * twoFormInner (selfDualEuc F) (antiSelfDualEuc F) +
        twoFormInner (antiSelfDualEuc F) (antiSelfDualEuc F) := by
    simp only [twoFormInner]
    have hterm : ∀ μ ν, gluonInner (F μ ν) (F μ ν) =
        gluonInner (selfDualEuc F μ ν) (selfDualEuc F μ ν) +
          2 * gluonInner (selfDualEuc F μ ν) (antiSelfDualEuc F μ ν) +
          gluonInner (antiSelfDualEuc F μ ν) (antiSelfDualEuc F μ ν) := by
      intro μ ν
      rw [hsum μ ν, gluonInner_add_left, gluonInner_add_right, gluonInner_add_right,
        gluonInner_symm (antiSelfDualEuc F μ ν) (selfDualEuc F μ ν)]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, selfDual_antiSelfDual_ortho hF]
  ring

theorem pontryaginDensity_split {n : ℕ} {F : Fin 4 → Fin 4 → suN n} (hF : IsTwoForm F) :
    twoFormInner F (hodgeStarEuc F) =
      twoFormInner (selfDualEuc F) (selfDualEuc F) -
        twoFormInner (antiSelfDualEuc F) (antiSelfDualEuc F) := by
  have hss : twoFormInner (hodgeStarEuc F) (hodgeStarEuc F) = twoFormInner F F := by
    rw [hodgeStarEuc_symmetric hF (hodgeStarEuc_isTwoForm F), hodgeStarEuc_involutive hF]
  have htermA : ∀ μ ν : Fin 4,
      gluonInner (selfDualEuc F μ ν) (selfDualEuc F μ ν) =
        (1 / 4 : ℝ) * (gluonInner (F μ ν) (F μ ν) + 2 * gluonInner (F μ ν) (hodgeStarEuc F μ ν) +
          gluonInner (hodgeStarEuc F μ ν) (hodgeStarEuc F μ ν)) := by
    intro μ ν
    dsimp [selfDualEuc]
    rw [gluonInner_smul_left, gluonInner_smul_right, gluonInner_add_left, gluonInner_add_right,
      gluonInner_add_right, gluonInner_symm (hodgeStarEuc F μ ν) (F μ ν)]
    ring
  have htermB : ∀ μ ν : Fin 4,
      gluonInner (antiSelfDualEuc F μ ν) (antiSelfDualEuc F μ ν) =
        (1 / 4 : ℝ) * (gluonInner (F μ ν) (F μ ν) - 2 * gluonInner (F μ ν) (hodgeStarEuc F μ ν) +
          gluonInner (hodgeStarEuc F μ ν) (hodgeStarEuc F μ ν)) := by
    intro μ ν
    dsimp [antiSelfDualEuc]
    rw [gluonInner_smul_left, gluonInner_smul_right, sub_eq_add_neg, gluonInner_add_left,
      gluonInner_add_right, gluonInner_add_right, gluonInner_neg_left, gluonInner_neg_right,
      gluonInner_neg_left, gluonInner_neg_right, gluonInner_symm (hodgeStarEuc F μ ν) (F μ ν)]
    ring
  have hA : twoFormInner (selfDualEuc F) (selfDualEuc F) =
      (1 / 4 : ℝ) * (twoFormInner F F + 2 * twoFormInner F (hodgeStarEuc F) +
        twoFormInner (hodgeStarEuc F) (hodgeStarEuc F)) := by
    simp only [twoFormInner]
    simp_rw [htermA, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : twoFormInner (antiSelfDualEuc F) (antiSelfDualEuc F) =
      (1 / 4 : ℝ) * (twoFormInner F F - 2 * twoFormInner F (hodgeStarEuc F) +
        twoFormInner (hodgeStarEuc F) (hodgeStarEuc F)) := by
    simp only [twoFormInner]
    simp_rw [htermB, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hA, hB, hss]
  ring

theorem bpst_bogomolny_bound {n : ℕ} {F : Fin 4 → Fin 4 → suN n} (hF : IsTwoForm F) :
    |twoFormInner F (hodgeStarEuc F)| ≤ twoFormInner F F := by
  rw [pontryaginDensity_split hF, yangMillsAction_selfDual_split hF]
  have hp : 0 ≤ twoFormInner (selfDualEuc F) (selfDualEuc F) := twoFormInner_nonneg _
  have hm : 0 ≤ twoFormInner (antiSelfDualEuc F) (antiSelfDualEuc F) := twoFormInner_nonneg _
  rw [abs_le]
  constructor <;> linarith

theorem bpst_instanton_action_saturated {n : ℕ} {F : Fin 4 → Fin 4 → suN n}
    (hsd : hodgeStarEuc F = F ∨ hodgeStarEuc F = fun μ ν => -F μ ν) :
    |twoFormInner F (hodgeStarEuc F)| = twoFormInner F F := by
  rcases hsd with hpos | hneg
  · rw [hpos, abs_of_nonneg (twoFormInner_nonneg F)]
  · have heq : twoFormInner F (fun μ ν => -F μ ν) = -twoFormInner F F := by
      simp only [twoFormInner, gluonInner_neg_right, Finset.sum_neg_distrib]
    rw [hneg, heq, abs_neg, abs_of_nonneg (twoFormInner_nonneg F)]

def chiralBagInteriorBaryon (θ : ℝ) : ℝ :=
  1 - (θ - Real.sin θ * Real.cos θ) / Real.pi

def chiralBagExteriorBaryon (θ : ℝ) : ℝ :=
  (θ - Real.sin θ * Real.cos θ) / Real.pi

theorem chiralBag_baryonNumber_radius_invariant (θ : ℝ → ℝ) (R : ℝ) :
    chiralBagInteriorBaryon (θ R) + chiralBagExteriorBaryon (θ R) = 1 := by
  unfold chiralBagInteriorBaryon chiralBagExteriorBaryon
  ring

end DualSuperconductorAndConfinement

section CenterVorticesAndZN

def centerAngle (n : ℕ) (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (n : ℝ)

def centerScalar (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp ((centerAngle n k : ℂ) * Complex.I)

def centerMatrix (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  centerScalar n k • (1 : Matrix (Fin n) (Fin n) ℂ)

theorem centerScalar_mul_conj (n : ℕ) (k : ℤ) :
    star (centerScalar n k) * centerScalar n k = 1 := by
  unfold centerScalar
  rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem centerScalar_pow_n {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    (centerScalar n k) ^ n = 1 := by
  unfold centerScalar centerAngle
  rw [← Complex.exp_nat_mul]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hexp : (n : ℂ) * ((((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hnC]
  rw [hexp]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem centerMatrix_mem_specialUnitaryGroup {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    centerMatrix n k ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hconj : star (centerScalar n k) * centerScalar n k = 1 := centerScalar_mul_conj n k
    have hmul : centerScalar n k * star (centerScalar n k) = 1 := by
      rw [mul_comm]; exact hconj
    have hprod : centerMatrix n k * (centerMatrix n k)ᴴ =
        (centerScalar n k * star (centerScalar n k)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [centerMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi; simp [hxi.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [Finset.sum_eq_zero]
        · simp [hij]
        · intro x _
          by_cases hix : i = x
          · subst hix; simp [Ne.symm hij]
          · simp [hix]
    rw [hprod, hmul, one_smul]
  · simp [centerMatrix, Fintype.card_fin, centerScalar_pow_n hn k]

theorem centerMatrix_commutes (n : ℕ) (k : ℤ) (A : Matrix (Fin n) (Fin n) ℂ) :
    centerMatrix n k * A = A * centerMatrix n k := by
  simp [centerMatrix]

theorem centerMatrix_adjoint_trivial {n : ℕ} (hn : n ≠ 0) (k : ℤ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    centerMatrix n k * A * (centerMatrix n k)ᴴ = A := by
  have hmem := (Matrix.mem_specialUnitaryGroup_iff.mp
    (centerMatrix_mem_specialUnitaryGroup hn k)).1
  have hU : centerMatrix n k * (centerMatrix n k)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hmem
  calc centerMatrix n k * A * (centerMatrix n k)ᴴ
      = A * centerMatrix n k * (centerMatrix n k)ᴴ := by rw [centerMatrix_commutes]
    _ = A * (centerMatrix n k * (centerMatrix n k)ᴴ) := by rw [Matrix.mul_assoc]
    _ = A * 1 := by rw [hU]
    _ = A := Matrix.mul_one A

theorem polyakovLoop_trace_zn_transform (n : ℕ) (k : ℤ) (L : Matrix (Fin n) (Fin n) ℂ) :
    (centerMatrix n k * L).trace = centerScalar n k * L.trace := by
  simp [centerMatrix, Matrix.trace_smul]

theorem polyakovLoop_zn_confinement_criterion {n : ℕ} (k : ℤ)
    (hne : centerScalar n k ≠ 1) (Φ : ℂ) :
    centerScalar n k * Φ = Φ ↔ Φ = 0 := by
  constructor
  · intro h
    have hsub : (centerScalar n k - 1) * Φ = 0 := by linear_combination h
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  · intro hΦ
    subst hΦ
    ring

end CenterVorticesAndZN

end QCDVacuum
