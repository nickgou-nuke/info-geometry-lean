/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open Filter

namespace InfoGeometry.Canonical.LivsicWignerSmithGramBridge

noncomputable section

/-! ## 1. Dissipative Open-Cavity Operators, Adjoint Symmetry, & Resolvent Difference Law -/

/-- Incoming/upper dissipative cavity operator `E I_Q - H_Q + i ε W Wᴴ`. -/
def livsicEffPlus {nP nQ : Type*} [Fintype nP] [DecidableEq nQ]
    (HQ : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E : ℝ) : Matrix nQ nQ ℂ :=
  (E : ℂ) • (1 : Matrix nQ nQ ℂ) - HQ + (Complex.I * (ε : ℂ)) • (W * W.conjTranspose)

/-- Outgoing/lower dissipative cavity operator `E I_Q - H_Q - i ε W Wᴴ`. -/
def livsicEffMinus {nP nQ : Type*} [Fintype nP] [DecidableEq nQ]
    (HQ : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E : ℝ) : Matrix nQ nQ ℂ :=
  (E : ℂ) • (1 : Matrix nQ nQ ℂ) - HQ - (Complex.I * (ε : ℂ)) • (W * W.conjTranspose)

/-- Multi-channel Livšic scattering matrix `S(E) = I_P - 2 i ε Wᴴ R_+(E) W`. -/
def livsicSMatrix {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ]
    (W : Matrix nQ nP ℂ) (Rplus : Matrix nQ nQ ℂ) (ε : ℝ) : Matrix nP nP ℂ :=
  (1 : Matrix nP nP ℂ) - (2 * Complex.I * (ε : ℂ)) • (W.conjTranspose * Rplus * W)

/-- Analytic energy derivative `S'(E) = 2 i ε Wᴴ R_+(E)² W` of the Livšic scattering matrix. -/
def livsicSMatrixDeriv {nP nQ : Type*} [Fintype nP] [Fintype nQ]
    (W : Matrix nQ nP ℂ) (Rplus : Matrix nQ nQ ℂ) (ε : ℝ) : Matrix nP nP ℂ :=
  (2 * Complex.I * (ε : ℂ)) • (W.conjTranspose * (Rplus * Rplus) * W)

/-- Matrix Wigner–Smith time-delay operator `Q_WS(E) = -i S(E)ᴴ S'(E)`. -/
def wignerSmithMatrix {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ]
    (W : Matrix nQ nP ℂ) (Rplus : Matrix nQ nQ ℂ) (ε : ℝ) : Matrix nP nP ℂ :=
  (-Complex.I) • ((livsicSMatrix W Rplus ε).conjTranspose * livsicSMatrixDeriv W Rplus ε)

lemma livsicEffPlus_conjTranspose
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nQ]
    {HQ : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian) (W : Matrix nQ nP ℂ) (ε E : ℝ) :
    (livsicEffPlus HQ W ε E).conjTranspose = livsicEffMinus HQ W ε E := by
  unfold livsicEffPlus livsicEffMinus
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hHQ.eq,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hE : star (E : ℂ) = (E : ℂ) := by simp
  have hI : star (Complex.I * (ε : ℂ)) = -(Complex.I * (ε : ℂ)) := by simp
  rw [hE, hI, neg_smul, ← sub_eq_add_neg]

/-- Fundamental dissipative resolvent identity `R_+ᴴ - R_+ = 2 i ε R_+ᴴ W Wᴴ R_+`. -/
theorem livsic_resolvent_diff
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) (ε E : ℝ)
    (hR_right : livsicEffPlus HQ W ε E * Rplus = 1) :
    Rplus.conjTranspose - Rplus =
      (2 * Complex.I * (ε : ℂ)) • (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus) := by
  have hRm_left : Rplus.conjTranspose * livsicEffMinus HQ W ε E = 1 := by
    simpa [Matrix.conjTranspose_mul, livsicEffPlus_conjTranspose hHQ W ε E] using
      congr_arg Matrix.conjTranspose hR_right
  have hdiff_op :
      livsicEffPlus HQ W ε E - livsicEffMinus HQ W ε E =
        (2 * Complex.I * (ε : ℂ)) • (W * W.conjTranspose) := by
    unfold livsicEffPlus livsicEffMinus
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    Rplus.conjTranspose - Rplus
        = Rplus.conjTranspose * (livsicEffPlus HQ W ε E * Rplus) -
            (Rplus.conjTranspose * livsicEffMinus HQ W ε E) * Rplus := by
              rw [hR_right, hRm_left, mul_one, one_mul]
    _ = (Rplus.conjTranspose *
          (livsicEffPlus HQ W ε E - livsicEffMinus HQ W ε E)) * Rplus := by
            rw [mul_sub, sub_mul, ← Matrix.mul_assoc Rplus.conjTranspose]
    _ = (2 * Complex.I * (ε : ℂ)) •
          (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus) := by
            rw [hdiff_op, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-! ## 2. Multi-Channel Unitarity & Livšic–Birman–Krein Determinant Theorem (`P ↔ Q` Bridge) -/

/-- Exact multi-channel unitarity `S(E)ᴴ S(E) = I_P` of the Livšic scattering matrix. -/
theorem livsicSMatrix_conjTranspose_mul_self
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) (ε E : ℝ)
    (hR_right : livsicEffPlus HQ W ε E * Rplus = 1) :
    (livsicSMatrix W Rplus ε).conjTranspose * livsicSMatrix W Rplus ε = 1 := by
  have hS_adj :
      (livsicSMatrix W Rplus ε).conjTranspose =
        1 + (2 * Complex.I * (ε : ℂ)) • (W.conjTranspose * Rplus.conjTranspose * W) := by
    unfold livsicSMatrix
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hI : star (2 * Complex.I * (ε : ℂ)) = -(2 * Complex.I * (ε : ℂ)) := by simp
    rw [hI, neg_smul, sub_neg_eq_add]
    simp only [Matrix.mul_assoc]
  rw [hS_adj]
  unfold livsicSMatrix
  let c : ℂ := 2 * Complex.I * (ε : ℂ)
  change (1 + c • (W.conjTranspose * Rplus.conjTranspose * W)) *
      (1 - c • (W.conjTranspose * Rplus * W)) = 1
  have hdiff := livsic_resolvent_diff hHQ W ε E hR_right
  change Rplus.conjTranspose - Rplus =
      c • (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus) at hdiff
  have hmid :
      (W.conjTranspose * Rplus.conjTranspose * W) - (W.conjTranspose * Rplus * W) -
          c • ((W.conjTranspose * Rplus.conjTranspose * W) * (W.conjTranspose * Rplus * W)) = 0 := by
    have hmul :
        (W.conjTranspose * Rplus.conjTranspose * W) * (W.conjTranspose * Rplus * W) =
          W.conjTranspose * (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus) * W := by
      simp only [Matrix.mul_assoc]
    have hsubW :
        (W.conjTranspose * Rplus.conjTranspose * W) - (W.conjTranspose * Rplus * W) =
          W.conjTranspose * (Rplus.conjTranspose - Rplus) * W := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hmul, hsubW, hdiff, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sub_self]
  calc
    (1 + c • (W.conjTranspose * Rplus.conjTranspose * W)) *
        (1 - c • (W.conjTranspose * Rplus * W))
        = 1 + c • ((W.conjTranspose * Rplus.conjTranspose * W) - (W.conjTranspose * Rplus * W) -
            c • ((W.conjTranspose * Rplus.conjTranspose * W) *
              (W.conjTranspose * Rplus * W))) := by
            simp only [add_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul,
              smul_smul, smul_sub, Matrix.mul_assoc]
            abel
    _ = 1 := by rw [hmid, smul_zero, add_zero]

/-- Sylvester / Weinstein–Aronszajn `P ↔ Q` determinant reciprocity `det(I_P - X Y) = det(I_Q - Y X)`. -/
theorem sylvester_det_one_sub_mul_comm
    {𝕜 nP nQ : Type*} [CommRing 𝕜]
    [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (X : Matrix nP nQ 𝕜) (Y : Matrix nQ nP 𝕜) :
    Matrix.det ((1 : Matrix nP nP 𝕜) - X * Y) =
      Matrix.det ((1 : Matrix nQ nQ 𝕜) - Y * X) := by
  simpa [sub_eq_add_neg, Matrix.neg_mul, Matrix.mul_neg] using
    Matrix.det_one_add_mul_comm (-X) Y

/-- Livšic–Birman–Krein Determinant Theorem:
    `det_P(S(E)) = det_Q(E I_Q - H_Q - i ε W Wᴴ) / det_Q(E I_Q - H_Q + i ε W Wᴴ)`. -/
theorem det_livsicSMatrix_eq_birmanKrein_ratio
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (HQ Rplus : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E : ℝ)
    (hR_right : livsicEffPlus HQ W ε E * Rplus = 1) :
    Matrix.det (livsicSMatrix W Rplus ε) =
      Matrix.det (livsicEffMinus HQ W ε E) / Matrix.det (livsicEffPlus HQ W ε E) := by
  have hdet_ne : Matrix.det (livsicEffPlus HQ W ε E) ≠ 0 := by
    intro h0
    have h1 : Matrix.det (livsicEffPlus HQ W ε E) * Matrix.det Rplus = 1 := by
      rw [← Matrix.det_mul, hR_right, Matrix.det_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let X : Matrix nP nQ ℂ := W.conjTranspose
  let Y : Matrix nQ nP ℂ := (2 * Complex.I * (ε : ℂ)) • (Rplus * W)
  have hS : livsicSMatrix W Rplus ε = 1 - X * Y := by
    unfold livsicSMatrix
    dsimp only [X, Y]
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  have hfac :
      livsicEffPlus HQ W ε E * (1 - Y * X) = livsicEffMinus HQ W ε E := by
    dsimp only [X, Y]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hR_right, Matrix.one_mul]
    unfold livsicEffPlus livsicEffMinus
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hS, sylvester_det_one_sub_mul_comm X Y]
  apply eq_div_of_mul_eq hdet_ne
  rw [mul_comm, ← Matrix.det_mul, hfac]

/-! ## 3. Certified Energy Derivative of `S(E)` & Matrix Wigner–Smith Gram Positivity -/

/-- Entrywise `HasDerivAt` of a certified dissipative resolvent family `E ↦ R(E)`:
    `d/dE R(E)|_{E₀} = -R(E₀)²`. -/
theorem hasDerivAt_livsic_resolvent_entry
    {nP nQ : Type*} [Fintype nP] [Fintype nQ] [DecidableEq nQ]
    (HQ : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E₀ : ℝ)
    (R : ℝ → Matrix nQ nQ ℂ)
    (hcert : ∀ E : ℝ, livsicEffPlus HQ W ε E * R E = 1)
    (hleft : R E₀ * livsicEffPlus HQ W ε E₀ = 1)
    (hcont : ∀ i j : nQ, ContinuousAt (fun E : ℝ => R E i j) E₀)
    (i j : nQ) :
    HasDerivAt (fun E : ℝ => R E i j) (-(R E₀ * R E₀) i j) E₀ := by
  have hdiff : ∀ E : ℝ, R E - R E₀ = -(((E : ℂ) - (E₀ : ℂ)) • (R E₀ * R E)) := by
    intro E
    have hop :
        livsicEffPlus HQ W ε E₀ - livsicEffPlus HQ W ε E =
          -(((E : ℂ) - (E₀ : ℂ)) • (1 : Matrix nQ nQ ℂ)) := by
      ext a b
      by_cases hab : a = b <;> simp [livsicEffPlus, Matrix.one_apply, hab] <;> ring
    calc
      R E - R E₀
          = (R E₀ * livsicEffPlus HQ W ε E₀) * R E -
              R E₀ * (livsicEffPlus HQ W ε E * R E) := by
                rw [hleft, hcert E, one_mul, mul_one]
      _ = R E₀ * ((livsicEffPlus HQ W ε E₀ - livsicEffPlus HQ W ε E) * R E) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = -(((E : ℂ) - (E₀ : ℂ)) • (R E₀ * R E)) := by
            rw [hop, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.one_mul,
              Matrix.mul_smul]
  rw [hasDerivAt_iff_tendsto]
  have hlim :
      Filter.Tendsto (fun E : ℝ => ‖∑ k : nQ, R E₀ i k * (R E k j - R E₀ k j)‖)
        (𝓝 E₀) (𝓝 0) := by
    have h0 :
        (∑ k : nQ, R E₀ i k * (R E₀ k j - R E₀ k j)) = 0 := by
      simp [sub_self]
    have hlim0 :
        Filter.Tendsto (fun E : ℝ => ∑ k : nQ, R E₀ i k * (R E k j - R E₀ k j))
          (𝓝 E₀) (𝓝 0) := by
      have hterm : ∀ k : nQ,
          Filter.Tendsto (fun E : ℝ => R E₀ i k * (R E k j - R E₀ k j)) (𝓝 E₀) (𝓝 0) := by
        intro k
        have hk := (tendsto_const_nhds (x := R E₀ i k)).mul
          ((hcont k j).tendsto.sub (tendsto_const_nhds (x := R E₀ k j)))
        simpa [sub_self, mul_zero] using hk
      induction (Finset.univ : Finset nQ) using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa [add_zero] using (hterm a).add ih
    simpa [norm_zero] using hlim0.norm
  refine hlim.congr' ?_
  filter_upwards with E
  have hdiffE :
      R E i j - R E₀ i j - (E - E₀) • (-(R E₀ * R E₀) i j) =
        -((E - E₀ : ℂ) * ∑ k : nQ, R E₀ i k * (R E k j - R E₀ k j)) := by
    have h1 := congr_fun (congr_fun (hdiff E) i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul] at h1
    rw [h1, Complex.real_smul, Complex.ofReal_sub]
    simp only [Matrix.mul_apply, Finset.mul_sum, mul_neg]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hnormE : ‖(E : ℂ) - (E₀ : ℂ)‖ = ‖E - E₀‖ := by
    simpa [Complex.ofReal_sub] using Complex.norm_real (E - E₀)
  rw [hdiffE, norm_neg, norm_mul, hnormE]
  by_cases hE : E = E₀
  · subst hE; simp
  · have hne : ‖E - E₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hE)
    rw [inv_mul_cancel_left₀ hne]

/-- Entrywise `HasDerivAt` of `E ↦ livsicSMatrix W (R E) ε a b` equals `livsicSMatrixDeriv`. -/
theorem hasDerivAt_livsicSMatrix_entry
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (HQ : Matrix nQ nQ ℂ) (W : Matrix nQ nP ℂ) (ε E₀ : ℝ)
    (R : ℝ → Matrix nQ nQ ℂ)
    (hcert : ∀ E : ℝ, livsicEffPlus HQ W ε E * R E = 1)
    (hleft : R E₀ * livsicEffPlus HQ W ε E₀ = 1)
    (hcont : ∀ i j : nQ, ContinuousAt (fun E : ℝ => R E i j) E₀)
    (a b : nP) :
    HasDerivAt (fun E : ℝ => livsicSMatrix W (R E) ε a b)
      (livsicSMatrixDeriv W (R E₀) ε a b) E₀ := by
  have hsum :
      HasDerivAt
        (fun E : ℝ => ∑ i : nQ, ∑ j : nQ, star (W i a) * R E i j * W j b)
        (∑ i : nQ, ∑ j : nQ, star (W i a) * (-(R E₀ * R E₀) i j) * W j b) E₀ := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hasDerivAt_livsic_resolvent_entry HQ W ε E₀ R hcert hleft hcont i j).const_mul
      (star (W i a))).mul_const (W j b)
  have hfun :
      (fun E : ℝ => livsicSMatrix W (R E) ε a b) =
        fun E : ℝ => (1 : Matrix nP nP ℂ) a b -
          (2 * Complex.I * (ε : ℂ)) * ∑ i : nQ, ∑ j : nQ, star (W i a) * R E i j * W j b := by
    ext E
    unfold livsicSMatrix
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hfun]
  convert (hsum.const_mul (2 * Complex.I * (ε : ℂ))).const_sub ((1 : Matrix nP nP ℂ) a b) using 1
  unfold livsicSMatrixDeriv
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.mul_sum, zero_sub]
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  congr 1
  ext i
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]

/-- Matrix Wigner–Smith Gram Factorization Theorem:
    `Q_WS(E) = -i S(E)ᴴ S'(E) = 2 ε (R_+(E) W)ᴴ (R_+(E) W)`. -/
theorem wignerSmithMatrix_eq_gram
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) (ε E : ℝ)
    (hR_right : livsicEffPlus HQ W ε E * Rplus = 1) :
    wignerSmithMatrix W Rplus ε =
      ((2 * ε : ℝ) : ℂ) • ((Rplus * W).conjTranspose * (Rplus * W)) := by
  have hS_adj :
      (livsicSMatrix W Rplus ε).conjTranspose =
        1 + (2 * Complex.I * (ε : ℂ)) • (W.conjTranspose * Rplus.conjTranspose * W) := by
    unfold livsicSMatrix
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hI : star (2 * Complex.I * (ε : ℂ)) = -(2 * Complex.I * (ε : ℂ)) := by simp
    rw [hI, neg_smul, sub_neg_eq_add]
    simp only [Matrix.mul_assoc]
  unfold wignerSmithMatrix livsicSMatrixDeriv
  rw [hS_adj]
  let c : ℂ := 2 * Complex.I * (ε : ℂ)
  have hdiff := livsic_resolvent_diff hHQ W ε E hR_right
  change Rplus.conjTranspose - Rplus =
      c • (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus) at hdiff
  have hR_sum :
      Rplus + c • (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus) = Rplus.conjTranspose := by
    rw [← hdiff, add_sub_cancel]
  have hcore :
      (1 + c • (W.conjTranspose * Rplus.conjTranspose * W)) *
          (W.conjTranspose * (Rplus * Rplus) * W) =
        (Rplus * W).conjTranspose * (Rplus * W) := by
    calc
      (1 + c • (W.conjTranspose * Rplus.conjTranspose * W)) *
          (W.conjTranspose * (Rplus * Rplus) * W)
          = W.conjTranspose *
              ((Rplus + c • (Rplus.conjTranspose * (W * W.conjTranspose) * Rplus)) * Rplus) *
                W := by
                  simp only [add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul,
                    Matrix.mul_add, Matrix.mul_assoc]
                  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = W.conjTranspose * (Rplus.conjTranspose * Rplus) * W := by rw [hR_sum]
      _ = (Rplus * W).conjTranspose * (Rplus * W) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  change (-Complex.I) • ((1 + c • (W.conjTranspose * Rplus.conjTranspose * W)) *
      (c • (W.conjTranspose * (Rplus * Rplus) * W))) = _
  rw [Matrix.mul_smul, hcore, smul_smul]
  congr 1
  dsimp only [c]
  push_cast
  have hI2 : -(Complex.I * (2 * Complex.I)) = (2 : ℂ) := by
    calc
      -(Complex.I * (2 * Complex.I)) = -(2 * (Complex.I * Complex.I)) := by ring
      _ = 2 := by rw [Complex.I_mul_I]; norm_num
  rw [← mul_assoc, neg_mul, hI2]

private lemma complex_re_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Complex.add_re, ih, Finset.sum_insert ha]

private lemma complex_im_finset_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Complex.add_im, ih, Finset.sum_insert ha]

/-- Unconditional Matrix Wigner–Smith Passivity: for any Hermitian cavity `HQ`, coupling `ε ≥ 0`,
    and external channel state `v`, `<v, Q_WS(E) v>` is purely real and nonnegative. -/
theorem wignerSmithMatrix_quadratic_nonneg
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ Rplus : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε) (E : ℝ)
    (hR_right : livsicEffPlus HQ W ε E * Rplus = 1)
    (v : nP → ℂ) :
    let qv := ∑ a : nP, star (v a) * ((wignerSmithMatrix W Rplus ε).mulVec v) a
    0 ≤ qv.re ∧ qv.im = 0 := by
  dsimp only
  rw [wignerSmithMatrix_eq_gram hHQ W ε E hR_right]
  let u : nQ → ℂ := (Rplus * W).mulVec v
  have hgram :
      (∑ a : nP,
          star (v a) * ((((2 * ε : ℝ) : ℂ) • ((Rplus * W).conjTranspose * (Rplus * W))).mulVec v) a) =
        ((2 * ε : ℝ) : ℂ) * ∑ q : nQ, star (u q) * u q := by
    have hsmul : ∀ a : nP,
        star (v a) * ((((2 * ε : ℝ) : ℂ) • ((Rplus * W).conjTranspose * (Rplus * W))).mulVec v) a =
          ((2 * ε : ℝ) : ℂ) * (star (v a) * ((Rplus * W).conjTranspose.mulVec u) a) := by
      intro a
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
      change star (v a) * (((2 * ε : ℝ) : ℂ) * ((Rplus * W).conjTranspose.mulVec u) a) = _
      simp only [mul_assoc, mul_left_comm, mul_comm]
    simp_rw [hsmul, ← Finset.mul_sum]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hstar : star (u q) = ∑ a : nP, star (v a) * star ((Rplus * W) q a) := by
      dsimp only [u]
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul]
    rw [hstar, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => by simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hgram]
  have hsum_re : (∑ q : nQ, star (u q) * u q).re = ∑ q : nQ, ((u q).re ^ 2 + (u q).im ^ 2) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun q _ => by simp; ring
  have hsum_im : (∑ q : nQ, star (u q) * u q).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => by simp; ring
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsum_re]
    exact mul_nonneg (mul_nonneg (by norm_num) hε)
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [Complex.mul_im, hsum_im]; simp

/-! ## 4. Lax–Phillips Causal Pole Confinement & Dark-Mode Decoupling -/

/-- Every eigenvalue `z` of the dissipative open-cavity operator `H_Q - i ε W Wᴴ` (`ε ≥ 0`)
    lies in the closed lower half-plane `Im(z) ≤ 0`, with `Im(z) = 0 ↔ Wᴴ u = 0` when `ε > 0`. -/
theorem dissipative_cavity_eigenvalue_im_nonpos
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    {HQ : Matrix nQ nQ ℂ} (hHQ : HQ.IsHermitian)
    (W : Matrix nQ nP ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {z : ℂ} {u : nQ → ℂ} (hu : u ≠ 0)
    (heig : (HQ - (Complex.I * (ε : ℂ)) • (W * W.conjTranspose)).mulVec u = z • u) :
    z.im ≤ 0 ∧ (0 < ε → (z.im = 0 ↔ W.conjTranspose.mulVec u = 0)) := by
  let w : nP → ℂ := W.conjTranspose.mulVec u
  have hquad_eq :
      (∑ i : nQ, star (u i) * (HQ.mulVec u) i) -
          (Complex.I * (ε : ℂ)) * (∑ p : nP, star (w p) * w p) =
        z * (∑ i : nQ, star (u i) * u i) := by
    have hlhs :
        (∑ i : nQ,
            star (u i) * ((HQ - (Complex.I * (ε : ℂ)) • (W * W.conjTranspose)).mulVec u) i) =
          z * (∑ i : nQ, star (u i) * u i) := by
      rw [heig]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [← hlhs]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hcross :
        (∑ i : nQ, star (u i) * (Complex.I * (ε : ℂ) * ((W * W.conjTranspose).mulVec u) i)) =
          (Complex.I * (ε : ℂ)) * ∑ p : nP, star (w p) * w p := by
      calc
        (∑ i : nQ, star (u i) * (Complex.I * (ε : ℂ) * ((W * W.conjTranspose).mulVec u) i))
            = (Complex.I * (ε : ℂ)) * (∑ i : nQ, star (u i) * (W.mulVec w) i) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Matrix.mulVec_mulVec]
                change star (u i) * (Complex.I * (ε : ℂ) * (W.mulVec w) i) =
                  Complex.I * (ε : ℂ) * (star (u i) * (W.mulVec w) i)
                simp only [mul_assoc, mul_comm]
        _ = (Complex.I * (ε : ℂ)) * ∑ p : nP, star (w p) * w p := by
                congr 1
                dsimp only [w]
                simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
                  Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => by
                  simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hcross]
  have hHQ_im : (∑ i : nQ, star (u i) * (HQ.mulVec u) i).im = 0 := by
    have hself :
        star (∑ i : nQ, star (u i) * (HQ.mulVec u) i) =
          ∑ j : nQ, star (u j) * (HQ.mulVec u) j := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hij : star (HQ i j) = HQ j i := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hHQ.eq j) i
      rw [hij]; ring
    have him := congr_arg Complex.im hself
    simp only [Complex.star_def, Complex.conj_im] at him ⊢
    linarith
  have hw_re : (∑ p : nP, star (w p) * w p).re = ∑ p : nP, ((w p).re ^ 2 + (w p).im ^ 2) := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun p _ => by simp; ring
  have hw_im : (∑ p : nP, star (w p) * w p).im = 0 := by
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun p _ => by simp; ring
  have hu_re : (∑ i : nQ, star (u i) * u i).re = ∑ i : nQ, ((u i).re ^ 2 + (u i).im ^ 2) := by
    rw [complex_re_finset_sum]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  have hu_im : (∑ i : nQ, star (u i) * u i).im = 0 := by
    rw [complex_im_finset_sum]
    exact Finset.sum_eq_zero fun i _ => by simp; ring
  have hu_pos : 0 < ∑ i : nQ, ((u i).re ^ 2 + (u i).im ^ 2) := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    have hi₀_pos : 0 < (u i₀).re ^ 2 + (u i₀).im ^ 2 := by
      by_contra hle
      have hre0 : (u i₀).re = 0 := by nlinarith [sq_nonneg (u i₀).re, sq_nonneg (u i₀).im]
      have him0 : (u i₀).im = 0 := by nlinarith [sq_nonneg (u i₀).re, sq_nonneg (u i₀).im]
      exact hi₀ (Complex.ext hre0 him0)
    exact lt_of_lt_of_le hi₀_pos
      (Finset.single_le_sum (fun i _ => add_nonneg (sq_nonneg (u i).re) (sq_nonneg (u i).im))
        (Finset.mem_univ i₀))
  have him_rel :
      -ε * (∑ p : nP, ((w p).re ^ 2 + (w p).im ^ 2)) =
        z.im * (∑ i : nQ, ((u i).re ^ 2 + (u i).im ^ 2)) := by
    have him := congr_arg Complex.im hquad_eq
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, hHQ_im, hw_re, hw_im, hu_re, hu_im] at him
    linarith
  have hw_nn : 0 ≤ ∑ p : nP, ((w p).re ^ 2 + (w p).im ^ 2) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, fun hε_pos => ⟨fun hz0 => ?_, fun hw0 => ?_⟩⟩
  · have hprod_nonpos : z.im * (∑ i : nQ, ((u i).re ^ 2 + (u i).im ^ 2)) ≤ 0 := by
      rw [← him_rel]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) hw_nn
    nlinarith [hu_pos, hprod_nonpos]
  · rw [hz0, zero_mul] at him_rel
    have hw_sum0 : ∑ p : nP, ((w p).re ^ 2 + (w p).im ^ 2) = 0 := by nlinarith
    have hall0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ =>
        add_nonneg (sq_nonneg (w p).re) (sq_nonneg (w p).im)).mp hw_sum0
    ext p
    have hp0 := hall0 p (Finset.mem_univ p)
    have hre0 : (w p).re = 0 := by nlinarith [sq_nonneg (w p).re, sq_nonneg (w p).im]
    have him0 : (w p).im = 0 := by nlinarith [sq_nonneg (w p).re, sq_nonneg (w p).im]
    exact Complex.ext hre0 him0
  · have hw_zero : w = 0 := hw0
    have hsum0 : ∑ p : nP, ((w p).re ^ 2 + (w p).im ^ 2) = 0 := by simp [hw_zero]
    rw [hsum0, mul_zero] at him_rel
    nlinarith

end

end InfoGeometry.Canonical.LivsicWignerSmithGramBridge
