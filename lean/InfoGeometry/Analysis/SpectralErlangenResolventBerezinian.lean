/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace SpectralErlangenResolventBerezinian

open Matrix

section RealCliffordModularSpectrum

structure CliffordModularData (n : ℕ) where
  J : Matrix (Fin n) (Fin n) ℝ
  ε : Matrix (Fin n) (Fin n) ℝ
  H : Matrix (Fin n) (Fin n) ℝ
  J_sq : J * J = -1
  ε_sq : ε * ε = 1
  J_ε_anticomm : J * ε = -(ε * J)
  H_symm : Hᵀ = H
  J_skew : Jᵀ = -J
  J_H_comm : J * H = H * J

def cliffordK {n : ℕ} (D : CliffordModularData n) : Matrix (Fin n) (Fin n) ℝ :=
  D.J * D.ε

theorem cliffordK_sq_one {n : ℕ} (D : CliffordModularData n) :
    cliffordK D * cliffordK D = 1 := by
  unfold cliffordK
  calc (D.J * D.ε) * (D.J * D.ε)
      = D.J * (D.ε * D.J) * D.ε := by simp only [Matrix.mul_assoc]
    _ = D.J * (-(D.J * D.ε)) * D.ε := by
          have h : D.ε * D.J = -(D.J * D.ε) := by
            rw [D.J_ε_anticomm, neg_neg]
          rw [h]
    _ = -((D.J * D.J) * (D.ε * D.ε)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -((-1) * 1) := by rw [D.J_sq, D.ε_sq]
    _ = 1 := by simp

theorem clifford_JH_skew {n : ℕ} (D : CliffordModularData n) :
    (D.J * D.H)ᵀ = -(D.J * D.H) := by
  rw [Matrix.transpose_mul, D.H_symm, D.J_skew, Matrix.mul_neg, D.J_H_comm]

theorem real_orthogonal_spectral_flow_unitary {n : ℕ} (D : CliffordModularData n) (t : ℝ) :
    let U := NormedSpace.exp (t • (D.J * D.H))
    Uᵀ * U = 1 := by
  intro U
  let A : Matrix (Fin n) (Fin n) ℝ := t • (D.J * D.H)
  have hA_skew : Aᵀ = -A := by
    simp only [A, Matrix.transpose_smul, clifford_JH_skew D, smul_neg]
  have hcomm : Commute Aᵀ A := by
    rw [hA_skew]
    exact Commute.neg_left (Commute.refl A)
  have hT : Uᵀ = NormedSpace.exp Aᵀ := by
    dsimp [U, A]
    exact (Matrix.exp_transpose A).symm
  rw [hT, ← Matrix.exp_add_of_commute Aᵀ A hcomm, hA_skew, neg_add_cancel, NormedSpace.exp_zero]

end RealCliffordModularSpectrum

section LocalFrobeniusOperator

def localFrobeniusOp {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    Matrix (Fin d) (Fin d) ℂ :=
  Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) • (ρ σ : Matrix (Fin d) (Fin d) ℂ)

theorem localFrobeniusOp_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [A, B] at h01

theorem localFrobeniusOp_pow_trace {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) (m : ℕ) :
    (localFrobeniusOp ρ p s σ ^ m).trace =
      Complex.exp (-((m : ℂ) * ((Real.log (p : ℝ) : ℂ) * s))) *
        ((ρ (σ ^ m) : Matrix (Fin d) (Fin d) ℂ)).trace := by
  unfold localFrobeniusOp
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.exp_nat_mul]
  have hpow : ((ρ σ : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) ^ m =
      (ρ (σ ^ m) : Matrix (Fin d) (Fin d) ℂ) := by
    rw [map_pow, Units.val_pow_eq_pow_val]
  rw [hpow]
  congr 2
  ring

end LocalFrobeniusOperator

section GradedSpectralBerezinianResolvent

private theorem hasDerivAt_det_one_add_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun w : ℂ => (1 + w • M).det) M.trace 0 := by
  have hdet : (fun w : ℂ => (1 + w • M).det) =
      fun w : ℂ => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, (1 + w • M) (σ i) i := by
    ext w
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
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

theorem hasDerivAt_resolvent_det {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z₀ : ℂ)
    (hdet : (z₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det ≠ 0) :
    HasDerivAt (fun z : ℂ => (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det)
      ((z₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det *
        ((z₀ • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹).trace) z₀ := by
  let A : Matrix (Fin n) (Fin n) ℂ := z₀ • 1 - H
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hfac : ∀ z : ℂ, z • (1 : Matrix (Fin n) (Fin n) ℂ) - H =
      A * (1 + (z - z₀) • A⁻¹) := by
    intro z
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hAinv]
    ext i j
    simp [A]
    ring
  have hdet_fac : (fun z : ℂ => (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det) =
      fun z : ℂ => A.det * (1 + (z - z₀) • A⁻¹).det := by
    ext z
    rw [hfac z, Matrix.det_mul]
  rw [hdet_fac]
  have hshift : HasDerivAt (fun z : ℂ => z - z₀) 1 z₀ := by
    simpa using (hasDerivAt_id z₀).sub_const z₀
  have hcomp : HasDerivAt (fun z : ℂ => (1 + (z - z₀) • A⁻¹).det) A⁻¹.trace z₀ := by
    have hd : HasDerivAt (fun w : ℂ => (1 + w • A⁻¹).det) A⁻¹.trace (z₀ - z₀) := by
      rw [sub_self]
      exact hasDerivAt_det_one_add_smul A⁻¹
    have hsub : (fun z : ℂ => (1 + (z - z₀) • A⁻¹).det) =
        (fun w : ℂ => (1 + w • A⁻¹).det) ∘ (fun z : ℂ => z - z₀) := rfl
    have hcomp' : HasDerivAt ((fun w : ℂ => (1 + w • A⁻¹).det) ∘ (fun z : ℂ => z - z₀))
        (A⁻¹.trace * 1) z₀ := HasDerivAt.comp z₀ hd hshift
    rw [hsub]
    exact hcomp'.congr_deriv (by ring)
  exact hcomp.const_mul A.det

def superTrace {n₀ n₁ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) : ℂ :=
  A₀.trace - A₁.trace

def berezinian {n₀ n₁ : ℕ}
    (A₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) : ℂ :=
  A₀.det / A₁.det

theorem graded_spectral_berezinian_resolvent_correspondence {n₀ n₁ : ℕ}
    (H₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (H₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (z₀ : ℂ)
    (h₀ : (z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀).det ≠ 0)
    (h₁ : (z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁).det ≠ 0) :
    let Ber := fun z : ℂ =>
      berezinian (z • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)
        (z • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)
    let B' := Ber z₀ *
      superTrace ((z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)⁻¹)
        ((z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)⁻¹)
    HasDerivAt Ber B' z₀ ∧
      B' / Ber z₀ =
        superTrace ((z₀ • (1 : Matrix (Fin n₀) (Fin n₀) ℂ) - H₀)⁻¹)
          ((z₀ • (1 : Matrix (Fin n₁) (Fin n₁) ℂ) - H₁)⁻¹) := by
  intro Ber B'
  have hd₀ := hasDerivAt_resolvent_det H₀ z₀ h₀
  have hd₁ := hasDerivAt_resolvent_det H₁ z₀ h₁
  have hdiv := hd₀.div hd₁ h₁
  have hBer_ne : Ber z₀ ≠ 0 := by
    dsimp [Ber, berezinian]
    exact div_ne_zero h₀ h₁
  have hderiv_eq : HasDerivAt Ber B' z₀ := by
    convert hdiv using 1
    · ext z; rfl
    · dsimp [B', Ber, berezinian, superTrace]
      field_simp [h₀, h₁]
  refine ⟨hderiv_eq, ?_⟩
  dsimp [B']
  rw [mul_div_cancel_left₀ _ hBer_ne]

end GradedSpectralBerezinianResolvent

section HilbertPolyaSpectralCriterion

theorem hermitian_eigenvalue_im_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : H.IsHermitian) {t : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : H *ᵥ v = t • v) :
    t.im = 0 := by
  have hsymm : star v ⬝ᵥ (H *ᵥ v) = star (H *ᵥ v) ⬝ᵥ v := by
    have hH' : Hᴴ = H := hH
    nth_rw 2 [← hH']
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec,
      Matrix.conjTranspose_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => by rw [star_star]; ring
  rw [heig, dotProduct_smul, star_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsymm
  have hnorm_pos : 0 < (star v ⬝ᵥ v).re := by
    have hre : (star v ⬝ᵥ v).re = ∑ i : Fin n, Complex.normSq (v i) := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hre]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact lt_of_lt_of_le (Complex.normSq_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _) (Finset.mem_univ i₀))
  have him_dot : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_im]
  have him := congrArg Complex.im hsymm
  simp only [Complex.mul_im, him_dot, mul_zero, zero_add, Complex.star_def, Complex.conj_im] at him
  have hsub : 2 * t.im * (star v ⬝ᵥ v).re = 0 := by linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hnorm_pos.ne')).resolve_left (by norm_num)

theorem hilbertPolya_conditional_RH {n : ℕ} (Ξ : ℂ → ℂ)
    (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.IsHermitian) (C : ℂ) (hC : C ≠ 0)
    (hspec : ∀ s : ℂ, Ξ s = C * (s • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det)
    {s : ℂ} (hzero : Ξ s = 0) :
    s.im = 0 := by
  rw [hspec s] at hzero
  have hdet : (s • (1 : Matrix (Fin n) (Fin n) ℂ) - H).det = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hC
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : H *ᵥ v = s • v := by
    have hsub : (s • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v - H *ᵥ v = 0 := by
      rwa [← Matrix.sub_mulVec]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsub
    exact (sub_eq_zero.mp hsub).symm
  exact hermitian_eigenvalue_im_zero H hH hv heig

end HilbertPolyaSpectralCriterion

end SpectralErlangenResolventBerezinian
