/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.SuperTraceBerezinian
import InfoGeometry.Analysis.LieExponentialTraceDeterminant
import InfoGeometry.Physics.WignerSmithKreinBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic

/-!
# Logarithmic Generators, Pseudo-Hermitian Conjugate Pairs, and Scattering Delays

Unifies four logarithmic-generator bridges in Lean 4:
1. Determinant additive character (`log |det(AB)| = log |det A| + log |det B|`)
   and real exponential trace (`det(exp(t A)) = exp(t tr A)`).
2. Supertrace–Berezinian compatibility (`Ber(exp diag) = exp(str diag)`) and
   real doubled modular flow (`σ_t(A) = U_t A U_t⁻¹` with commutator derivation).
3. Mannheim's pseudo-Hermitian conjugate-pair resonance model (`arXiv:2605.28756`):
   `H = diag(E + iΓ, E - iΓ)` satisfies `Hᴴ η = η H`, its time evolution
   `U(t) = exp(-i (t/ℏ) H)` preserves `η` (`U(t)ᴴ η U(t) = η`), while
   `tr H = 2 E` and `det U(t) = exp(-2 i t E / ℏ)` cancel the `±Γ` exponents.
4. Elastic and multichannel Wigner–Smith scattering time-delay logarithmic
   derivatives (`Q = -i ℏ S⁻¹ S'`, `tr Q = -i ℏ (log det S)'`).
-/

noncomputable section

namespace InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge

open Complex Matrix
open scoped Matrix.Norms.L2Operator

/-! ## 1. Determinant Additive Character & Exponential Trace -/

section DeterminantCharacter

theorem logAbsDet_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Real.log |(A * B).det| = Real.log |A.det| + Real.log |B.det| := by
  rw [Matrix.det_mul, abs_mul, Real.log_mul (abs_ne_zero.mpr hA) (abs_ne_zero.mpr hB)]

theorem det_exp_real_trace {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    (InfoGeometry.Analysis.LieExponentialTraceDeterminant.lieExponentialPath A t).det =
      Real.exp (t * Matrix.trace A) :=
  InfoGeometry.Analysis.LieExponentialTraceDeterminant.det_lieExponentialPath A t

end DeterminantCharacter

/-! ## 2. Supertrace–Berezinian & Real Doubled Modular Flow -/

section SupertraceAndRealModular

theorem berezinian_exp_eq_exp_supertrace (a d : ℝ) :
    Audit.SuperTraceBerezinian.SuperMatrix.berezinian
        ⟨Real.exp a, 0, 0, Real.exp d⟩ =
      Real.exp (Audit.SuperTraceBerezinian.SuperMatrix.supertrace ⟨a, 0, 0, d⟩) := by
  simpa [Audit.SuperTraceBerezinian.SuperMatrix.exp_diag] using
    Audit.SuperTraceBerezinian.SuperMatrix.berezinian_exp_diag ⟨a, 0, 0, d⟩

def realDoubledModularU {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  NormedSpace.exp ((-t) • (I_R * K_mod))

def realDoubledModularFlow {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod A : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  realDoubledModularU I_R K_mod t * A * realDoubledModularU I_R K_mod (-t)

theorem realDoubledModularU_add {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod : Matrix n n ℝ) (s t : ℝ) :
    realDoubledModularU I_R K_mod (s + t) =
      realDoubledModularU I_R K_mod s * realDoubledModularU I_R K_mod t := by
  unfold realDoubledModularU
  have hcomm : Commute ((-s) • (I_R * K_mod)) ((-t) • (I_R * K_mod)) :=
    (Commute.refl (I_R * K_mod)).smul_left (-s) |>.smul_right (-t)
  rw [neg_add, add_smul, Matrix.exp_add_of_commute _ _ hcomm]

theorem realDoubledModularU_zero {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod : Matrix n n ℝ) :
    realDoubledModularU I_R K_mod 0 = 1 := by
  simp [realDoubledModularU, NormedSpace.exp_zero]

theorem realDoubledModularU_mul_neg {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod : Matrix n n ℝ) (t : ℝ) :
    realDoubledModularU I_R K_mod t * realDoubledModularU I_R K_mod (-t) = 1 := by
  rw [← realDoubledModularU_add, add_neg_cancel, realDoubledModularU_zero]

theorem realDoubledModularFlow_add {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod A : Matrix n n ℝ) (s t : ℝ) :
    realDoubledModularFlow I_R K_mod A (s + t) =
      realDoubledModularFlow I_R K_mod (realDoubledModularFlow I_R K_mod A t) s := by
  unfold realDoubledModularFlow
  rw [realDoubledModularU_add I_R K_mod s t]
  have hneg : -(s + t) = -t + -s := by ring
  rw [hneg, realDoubledModularU_add I_R K_mod (-t) (-s)]
  simp only [Matrix.mul_assoc]

theorem realDoubledModularFlow_hasDerivAt_zero {n : Type*} [Fintype n] [DecidableEq n]
    (I_R K_mod A : Matrix n n ℝ) :
    HasDerivAt (realDoubledModularFlow I_R K_mod A)
      (-(I_R * K_mod) * A + A * (I_R * K_mod)) 0 := by
  have hpos : HasDerivAt (realDoubledModularU I_R K_mod) (-(I_R * K_mod)) 0 := by
    have hfn : realDoubledModularU I_R K_mod = fun t => NormedSpace.exp (t • (-(I_R * K_mod))) := by
      funext t
      simp [realDoubledModularU, smul_neg, neg_smul]
    rw [hfn]
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(I_R * K_mod)) (0 : ℝ)
  have hneg : HasDerivAt (fun t => realDoubledModularU I_R K_mod (-t)) (I_R * K_mod) 0 := by
    have hfn : (fun t => realDoubledModularU I_R K_mod (-t)) =
        fun t => NormedSpace.exp (t • (I_R * K_mod)) := by
      funext t
      simp [realDoubledModularU]
    rw [hfn]
    simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (I_R * K_mod) (0 : ℝ)
  have hleft : HasDerivAt (fun t => realDoubledModularU I_R K_mod t * A)
      (-(I_R * K_mod) * A) 0 := hpos.mul_const A
  have hfull := hleft.mul hneg
  rw [show -(I_R * K_mod) * A + A * (I_R * K_mod) =
      -(I_R * K_mod) * A * realDoubledModularU I_R K_mod (-0) +
        realDoubledModularU I_R K_mod 0 * A * (I_R * K_mod) by
    rw [neg_zero, realDoubledModularU_zero, Matrix.mul_one, Matrix.one_mul]]
  exact hfull

end SupertraceAndRealModular

/-! ## 3. Mannheim Pseudo-Hermitian Conjugate-Pair & Krein Evolution -/

section MannheimPseudoHermitian

def conjPairHam (E Γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(E : ℂ) + Complex.I * (Γ : ℂ), 0; 0, (E : ℂ) - Complex.I * (Γ : ℂ)]

def kreinSwapEta : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

private def conjPairHam01 : Matrix (Fin 2) (Fin 2) ℂ := conjPairHam 0 1

theorem conjPairHam_kreinSwapEta_noncomm :
    conjPairHam01 * kreinSwapEta ≠ kreinSwapEta * conjPairHam01 := by
  intro h
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 1) h
  simp [conjPairHam01, conjPairHam, kreinSwapEta, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h01
  have hI : Complex.I = 0 := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  exact Complex.I_ne_zero hI

theorem conjPairHam_pseudoHermitian (E Γ : ℝ) :
    (conjPairHam E Γ)ᴴ * kreinSwapEta = kreinSwapEta * conjPairHam E Γ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjPairHam, kreinSwapEta, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.conj_ofReal, Complex.conj_I] <;> ring

theorem conjPairHam_trace (E Γ : ℝ) :
    Matrix.trace (conjPairHam E Γ) = 2 * (E : ℂ) := by
  simp [conjPairHam, Matrix.trace, Fin.sum_univ_two]
  ring

private lemma exp_diag2 (a b : ℂ) :
    NormedSpace.exp !![a, 0; 0, b] = !![Complex.exp a, 0; 0, Complex.exp b] := by
  have hdiag : !![a, 0; 0, b] = Matrix.diagonal ![a, b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Complex.exp_eq_exp_ℂ]

def conjPairEvolution (E Γ t ℏ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ)

theorem conjPairEvolution_eq_diag (E Γ t ℏ : ℝ) :
    conjPairEvolution E Γ t ℏ =
      !![Complex.exp (-Complex.I * (t / ℏ : ℝ) * ((E : ℂ) + Complex.I * Γ)), 0;
         0, Complex.exp (-Complex.I * (t / ℏ : ℝ) * ((E : ℂ) - Complex.I * Γ))] := by
  unfold conjPairEvolution conjPairHam
  have hsmul :
      (-Complex.I * ((t / ℏ : ℝ) : ℂ)) •
          !![(E : ℂ) + Complex.I * (Γ : ℂ), 0; 0, (E : ℂ) - Complex.I * (Γ : ℂ)] =
        !![-Complex.I * (t / ℏ : ℝ) * ((E : ℂ) + Complex.I * Γ), 0;
           0, -Complex.I * (t / ℏ : ℝ) * ((E : ℂ) - Complex.I * Γ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_assoc]
  rw [hsmul, exp_diag2]

theorem conjPairEvolution_krein_unitary (E Γ t ℏ : ℝ) :
    (conjPairEvolution E Γ t ℏ)ᴴ * kreinSwapEta * conjPairEvolution E Γ t ℏ =
      kreinSwapEta := by
  rw [conjPairEvolution_eq_diag]
  set α : ℂ := -Complex.I * (t / ℏ : ℝ) * ((E : ℂ) + Complex.I * Γ)
  set β : ℂ := -Complex.I * (t / ℏ : ℝ) * ((E : ℂ) - Complex.I * Γ)
  have hstar_α : starRingEnd ℂ α = -β := by
    simp only [α, β, map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hstar_β : starRingEnd ℂ β = -α := by
    simp only [α, β, map_mul, map_sub, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hprod1 : Complex.exp (starRingEnd ℂ α) * Complex.exp β = 1 := by
    rw [hstar_α, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hprod2 : Complex.exp (starRingEnd ℂ β) * Complex.exp α = 1 := by
    rw [hstar_β, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [kreinSwapEta, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Fin.zero_eta, Fin.mk_one,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.head_cons,
      RCLike.star_def, star_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul,
      map_zero, ← Complex.exp_conj]
  · exact hprod1
  · exact hprod2

theorem conjPairEvolution_det (E Γ t ℏ : ℝ) :
    (conjPairEvolution E Γ t ℏ).det =
      Complex.exp (-2 * Complex.I * (t / ℏ : ℝ) * E) := by
  rw [conjPairEvolution_eq_diag, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, sub_zero, ← Complex.exp_add]
  congr 1
  ring

/-- **Determinant Blindness to Balanced Hyperbolic Evolution**:
For any `E, Γ, t, ℏ : ℝ`, the determinant modulus is identically `1` (`log ‖det U‖ = 0`) and
the generator trace has zero real part, yet:
1. The upper/lower eigenvectors experience genuine hyperbolic growth `exp (Γ t / ℏ)` and decay
   `exp (-Γ t / ℏ)` (`≠ 1` whenever `Γ ≠ 0`, `t ≠ 0`, `ℏ ≠ 0`);
2. Distinct decay rates `Γ₁ ≠ Γ₂` produce identical `det U` and identical generator trace `tr A`
   while producing distinct generators `A₁ ≠ A₂` and distinct evolutions `U₁ ≠ U₂`. -/
theorem conjPairEvolution_det_blind_to_hyperbolic_growth (E Γ t ℏ : ℝ) :
    Real.log ‖(conjPairEvolution E Γ t ℏ).det‖ = 0 ∧
    ((((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ).trace).re = 0) ∧
    ‖(conjPairEvolution E Γ t ℏ *ᵥ ![1, 0]) 0‖ = Real.exp (Γ * t / ℏ) ∧
    ‖(conjPairEvolution E Γ t ℏ *ᵥ ![0, 1]) 1‖ = Real.exp (-(Γ * t / ℏ)) ∧
    (∀ Γ₁ Γ₂ : ℝ, Γ₁ ≠ Γ₂ → t ≠ 0 → ℏ ≠ 0 →
      (conjPairEvolution E Γ₁ t ℏ).det = (conjPairEvolution E Γ₂ t ℏ).det ∧
      ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₁).trace =
        ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₂).trace ∧
      (-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₁ ≠
        (-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₂ ∧
      conjPairEvolution E Γ₁ t ℏ ≠ conjPairEvolution E Γ₂ t ℏ) := by
  have hlog : Real.log ‖(conjPairEvolution E Γ t ℏ).det‖ = 0 := by
    rw [conjPairEvolution_det, Complex.norm_exp]
    have hre : (-2 * Complex.I * (t / ℏ : ℝ) * (E : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [hre, Real.exp_zero, Real.log_one]
  have htr_re : (((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ).trace).re = 0 := by
    rw [Matrix.trace_smul, smul_eq_mul, conjPairHam_trace]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hgrow : ‖(conjPairEvolution E Γ t ℏ *ᵥ ![1, 0]) 0‖ = Real.exp (Γ * t / ℏ) := by
    rw [conjPairEvolution_eq_diag]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, mul_zero, add_zero, Complex.norm_exp]
    congr 1
    have hre : (-Complex.I * ((t / ℏ : ℝ) : ℂ) * ((E : ℂ) + Complex.I * (Γ : ℂ))).re =
        Γ * t / ℏ := by
      simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    exact hre
  have hdecay : ‖(conjPairEvolution E Γ t ℏ *ᵥ ![0, 1]) 1‖ = Real.exp (-(Γ * t / ℏ)) := by
    rw [conjPairEvolution_eq_diag]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_zero, mul_one, zero_add, Complex.norm_exp]
    congr 1
    have hre : (-Complex.I * ((t / ℏ : ℝ) : ℂ) * ((E : ℂ) - Complex.I * (Γ : ℂ))).re =
        -(Γ * t / ℏ) := by
      simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
      ring
    exact hre
  refine ⟨hlog, htr_re, hgrow, hdecay, ?_⟩
  intro Γ₁ Γ₂ hΓ ht hℏ
  have hdet : (conjPairEvolution E Γ₁ t ℏ).det = (conjPairEvolution E Γ₂ t ℏ).det := by
    rw [conjPairEvolution_det, conjPairEvolution_det]
  have htr : ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₁).trace =
      ((-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₂).trace := by
    simp only [Matrix.trace_smul, smul_eq_mul, conjPairHam_trace]
  have hgen : (-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₁ ≠
      (-Complex.I * ((t / ℏ : ℝ) : ℂ)) • conjPairHam E Γ₂ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) heq
    simp only [Matrix.smul_apply, smul_eq_mul, conjPairHam, Matrix.of_apply,
      Matrix.cons_val_zero] at h00
    have hnz : (-Complex.I * ((t / ℏ : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (div_ne_zero ht hℏ))
    have h2 := mul_left_cancel₀ hnz h00
    have h3 : Complex.I * (Γ₁ : ℂ) = Complex.I * (Γ₂ : ℂ) := by
      linear_combination h2
    have h4 := mul_left_cancel₀ Complex.I_ne_zero h3
    exact hΓ (Complex.ofReal_injective h4)
  have hevol : conjPairEvolution E Γ₁ t ℏ ≠ conjPairEvolution E Γ₂ t ℏ := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => ‖(M *ᵥ ![1, 0]) 0‖) heq
    have hg1 : ‖(conjPairEvolution E Γ₁ t ℏ *ᵥ ![1, 0]) 0‖ = Real.exp (Γ₁ * t / ℏ) := by
      rw [conjPairEvolution_eq_diag]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, add_zero, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    have hg2 : ‖(conjPairEvolution E Γ₂ t ℏ *ᵥ ![1, 0]) 0‖ = Real.exp (Γ₂ * t / ℏ) := by
      rw [conjPairEvolution_eq_diag]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, add_zero, Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
      ring
    rw [hg1, hg2] at h00
    have harg := Real.exp_injective h00
    have hmul : Γ₁ * (t / ℏ) = Γ₂ * (t / ℏ) := by
      linarith [(show Γ₁ * t / ℏ = Γ₁ * (t / ℏ) by ring),
        (show Γ₂ * t / ℏ = Γ₂ * (t / ℏ) by ring)]
    exact hΓ (mul_right_cancel₀ (div_ne_zero ht hℏ) hmul)
  exact ⟨hdet, htr, hgen, hevol⟩

theorem conjPairEvolution_norm_det_eq_one (E Γ t ℏ : ℝ) :
    ‖(conjPairEvolution E Γ t ℏ).det‖ = 1 := by
  rw [conjPairEvolution_det]
  have harg : -2 * Complex.I * ((t / ℏ : ℝ) : ℂ) * (E : ℂ) =
      ((-2 * (t / ℏ) * E : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem conjPairEvolution_log_norm_det_eq_zero (E Γ t ℏ : ℝ) :
    Real.log ‖(conjPairEvolution E Γ t ℏ).det‖ = 0 := by
  rw [conjPairEvolution_norm_det_eq_one, Real.log_one]

theorem conjPairEvolution_hyperbolic_factor (E Γ t ℏ : ℝ) :
    conjPairEvolution E Γ t ℏ =
      Complex.exp (-Complex.I * (t / ℏ : ℝ) * E) •
        !![Complex.exp (((t / ℏ) * Γ : ℝ) : ℂ), 0;
           0, Complex.exp (-(((t / ℏ) * Γ : ℝ) : ℂ))] := by
  rw [conjPairEvolution_eq_diag]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul]
  · rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]
  · rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; simp [Complex.I_sq]; ring

theorem conjPairEvolution_entry_norms (E Γ t ℏ : ℝ) :
    ‖conjPairEvolution E Γ t ℏ 0 0‖ = Real.exp ((t / ℏ) * Γ) ∧
      ‖conjPairEvolution E Γ t ℏ 1 1‖ = Real.exp (-((t / ℏ) * Γ)) := by
  rw [conjPairEvolution_hyperbolic_factor]
  have hphase : ‖Complex.exp (-Complex.I * ((t / ℏ : ℝ) : ℂ) * (E : ℂ))‖ = 1 := by
    have harg : -Complex.I * ((t / ℏ : ℝ) : ℂ) * (E : ℂ) =
        ((-(t / ℏ) * E : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  constructor
  · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      smul_eq_mul, norm_mul, hphase, one_mul, Complex.norm_exp_ofReal]
  · simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, norm_mul, hphase, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]

theorem conjPairEvolution_growth_despite_det_cancellation
    {E Γ t ℏ : ℝ} (hpos : 0 < (t / ℏ) * Γ) :
    Real.log ‖(conjPairEvolution E Γ t ℏ).det‖ = 0 ∧
      1 < ‖conjPairEvolution E Γ t ℏ 0 0‖ ∧
      ‖conjPairEvolution E Γ t ℏ 1 1‖ < 1 := by
  refine ⟨conjPairEvolution_log_norm_det_eq_zero E Γ t ℏ, ?_, ?_⟩
  · rw [(conjPairEvolution_entry_norms E Γ t ℏ).1]
    exact Real.one_lt_exp_iff.mpr hpos
  · rw [(conjPairEvolution_entry_norms E Γ t ℏ).2]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)

theorem conjPairHam_ne_scalar_trace_of_ne_zero {E Γ : ℝ} (hΓ : Γ ≠ 0) :
    conjPairHam E Γ ≠ ((1 / 2 : ℂ) * Matrix.trace (conjPairHam E Γ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
  rw [conjPairHam_trace] at h00
  simp only [conjPairHam, Matrix.of_apply, Matrix.cons_val_zero, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul] at h00
  have hIΓ : Complex.I * (Γ : ℂ) = 0 := by linear_combination h00
  have hΓc : (Γ : ℂ) = 0 := (mul_eq_zero.mp hIΓ).resolve_left Complex.I_ne_zero
  exact hΓ (Complex.ofReal_eq_zero.mp hΓc)

end MannheimPseudoHermitian

/-! ## 4. Scattering Log-Derivative & Wigner–Smith Time Delay -/

section ScatteringLogDerivative

def elasticScatteringSMatrix (δ : ℝ → ℝ) (E : ℝ) : ℂ :=
  Complex.exp (2 * Complex.I * (δ E : ℂ))

theorem elastic_wignerSmith_timeDelay {δ : ℝ → ℝ} {δ' E ℏ : ℝ}
    (hδ : HasDerivAt δ δ' E) :
    -Complex.I * (ℏ : ℂ) * (elasticScatteringSMatrix δ E)⁻¹ *
        deriv (elasticScatteringSMatrix δ) E =
      2 * (ℏ : ℂ) * (δ' : ℂ) := by
  have hδc : HasDerivAt (fun x : ℝ => (δ x : ℂ)) (δ' : ℂ) E :=
    hδ.ofReal_comp
  have hexp : HasDerivAt (elasticScatteringSMatrix δ)
      (elasticScatteringSMatrix δ E * (2 * Complex.I * (δ' : ℂ))) E := by
    unfold elasticScatteringSMatrix
    have hmul : HasDerivAt (fun x : ℝ => 2 * Complex.I * (δ x : ℂ))
        (2 * Complex.I * (δ' : ℂ)) E := hδc.const_mul (2 * Complex.I)
    simpa [mul_comm] using hmul.cexp
  rw [hexp.deriv]
  have hne : elasticScatteringSMatrix δ E ≠ 0 := Complex.exp_ne_zero _
  calc
    -Complex.I * (ℏ : ℂ) * (elasticScatteringSMatrix δ E)⁻¹ *
        (elasticScatteringSMatrix δ E * (2 * Complex.I * (δ' : ℂ)))
      = ((elasticScatteringSMatrix δ E)⁻¹ * elasticScatteringSMatrix δ E) *
          ((-Complex.I * Complex.I) * (2 * (ℏ : ℂ) * (δ' : ℂ))) := by ring
    _ = 1 * (1 * (2 * (ℏ : ℂ) * (δ' : ℂ))) := by
          rw [inv_mul_cancel₀ hne]
          simp [Complex.I_sq]
    _ = 2 * (ℏ : ℂ) * (δ' : ℂ) := by ring

theorem multichannel_wignerSmith_trace
    {n : Type*} [Fintype n] [DecidableEq n]
    {S : ℝ → Matrix n n ℂ} {v : Matrix n n ℂ} {E : ℝ} (ℏ : ℝ)
    (hS : HasDerivAt S v E) (hunitary : S E ∈ unitary (Matrix n n ℂ)) :
    Matrix.trace ((-Complex.I * (ℏ : ℂ)) • (star (S E) * v)) =
      -Complex.I * (ℏ : ℂ) * logDeriv (fun s => (S s).det) E := by
  have hbase :=
    InfoGeometry.Physics.WignerSmithKrein.trace_wignerSmith_eq_neg_I_mul_logDeriv_det hS hunitary
  have hscale :
      (-Complex.I * (ℏ : ℂ)) • (star (S E) * v) =
        (ℏ : ℂ) • ((-Complex.I) • (star (S E) * v)) := by
    rw [smul_smul, mul_comm]
  rw [hscale, Matrix.trace_smul, smul_eq_mul, hbase]
  ring

end ScatteringLogDerivative

/-! ## 5. Complex Log-Determinant Magnitude and Phase Readout -/

section ComplexLogDetPhaseReadout

theorem complex_logDeriv_det_eq_trace
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hunit : IsUnit (A t)) :
    logDeriv (fun s => (A s).det) t = Matrix.trace ((A t)⁻¹ * A') := by
  have hEntries (i j : n) : HasDerivAt (fun s => A s i j) (A' i j) t :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA
  have hdet := InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hEntries hunit
  have hdet_ne : (A t).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (A t)).mp hunit |>.ne_zero
  rw [logDeriv_apply, hdet.deriv, mul_comm ((A t).det), mul_div_cancel_right₀ _ hdet_ne]

theorem hasDerivAt_log_norm_det_eq_re_trace
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hunit : IsUnit (A t)) :
    HasDerivAt (fun s => Real.log ‖(A s).det‖)
      (Matrix.trace ((A t)⁻¹ * A')).re t := by
  have hEntries (i j : n) : HasDerivAt (fun s => A s i j) (A' i j) t :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA
  have hdet := InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hEntries hunit
  have hdet_ne : (A t).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (A t)).mp hunit |>.ne_zero
  have hnsq_pos : 0 < Complex.normSq ((A t).det) := Complex.normSq_pos.mpr hdet_ne
  have hre : HasDerivAt (fun s => ((A s).det).re)
      (((A t).det * Matrix.trace ((A t)⁻¹ * A')).re) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdet
  have him : HasDerivAt (fun s => ((A s).det).im)
      (((A t).det * Matrix.trace ((A t)⁻¹ * A')).im) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdet
  have hnsq : HasDerivAt (fun s => Complex.normSq ((A s).det))
      (2 * (((A t).det).re * ((A t).det * Matrix.trace ((A t)⁻¹ * A')).re +
        ((A t).det).im * ((A t).det * Matrix.trace ((A t)⁻¹ * A')).im)) t := by
    have hsq1 := hre.pow 2
    have hsq2 := him.pow 2
    have hsum := hsq1.add hsq2
    have hnormSq_eq : (fun s => Complex.normSq ((A s).det)) =
        (fun s => ((A s).det).re ^ 2 + ((A s).det).im ^ 2) := by
      ext s; simp [Complex.normSq_apply, sq]
    rw [hnormSq_eq]
    convert hsum using 1
    ring
  have hhalf : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (Complex.normSq ((A s).det)))
      ((1 / 2 : ℝ) * ((2 * (((A t).det).re * ((A t).det * Matrix.trace ((A t)⁻¹ * A')).re +
        ((A t).det).im * ((A t).det * Matrix.trace ((A t)⁻¹ * A')).im)) /
        Complex.normSq ((A t).det))) t :=
    (hnsq.log hnsq_pos.ne').const_mul (1 / 2 : ℝ)
  have hfun_eq : (fun s => Real.log ‖(A s).det‖) =
      (fun s => (1 / 2 : ℝ) * Real.log (Complex.normSq ((A s).det))) := by
    ext s
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    ring
  rw [hfun_eq]
  convert hhalf using 1
  set z := (A t).det
  set w := Matrix.trace ((A t)⁻¹ * A')
  have hnz_sq : z.re * z.re + z.im * z.im ≠ 0 := by
    simpa [Complex.normSq_apply] using hnsq_pos.ne'
  have hnz2 : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    simpa [sq] using hnz_sq
  rw [Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im]
  field_simp [hnz2]
  ring

theorem hasDerivAt_complex_log_det_and_phase_readout
    {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hunit : IsUnit (A t))
    (hslit : (A t).det ∈ Complex.slitPlane) :
    HasDerivAt (fun s => Complex.log (A s).det) (Matrix.trace ((A t)⁻¹ * A')) t ∧
      HasDerivAt (fun s => Complex.arg (A s).det) (Matrix.trace ((A t)⁻¹ * A')).im t := by
  have hEntries (i j : n) : HasDerivAt (fun s => A s i j) (A' i j) t :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA
  have hdet := InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hEntries hunit
  have hdet_ne : (A t).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (A t)).mp hunit |>.ne_zero
  have hlog : HasDerivAt (fun s => Complex.log (A s).det) (Matrix.trace ((A t)⁻¹ * A')) t := by
    have h1 := (Complex.hasDerivAt_log hslit).scomp t hdet
    have hval : ((A t).det * Matrix.trace ((A t)⁻¹ * A')) • ((A t).det)⁻¹ =
        Matrix.trace ((A t)⁻¹ * A') := by
      simp only [smul_eq_mul]
      field_simp [hdet_ne]
    exact hval ▸ h1
  have harg : HasDerivAt (fun s => Complex.arg (A s).det) (Matrix.trace ((A t)⁻¹ * A')).im t := by
    have him : HasDerivAt (fun s => (Complex.log (A s).det).im)
        (Matrix.trace ((A t)⁻¹ * A')).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
    simpa [Complex.log_im] using him
  exact ⟨hlog, harg⟩

end ComplexLogDetPhaseReadout

/-! ## 5. Complex Logarithmic Determinant, Phase Readout & Berry Connection -/

section ComplexLogDetAndBerryPhase

/-- Full complex logarithmic determinant `log (det A) = log ‖det A‖ + i arg(det A)`. -/
def complexLogDet {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℂ :=
  Complex.log A.det

/-- Exact real-magnitude and imaginary-phase decomposition of `complexLogDet`. -/
theorem complexLogDet_re_im_split {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    (complexLogDet A).re = Real.log ‖A.det‖ ∧
    (complexLogDet A).im = Complex.arg A.det ∧
    complexLogDet A = (Real.log ‖A.det‖ : ℂ) + Complex.I * (Complex.arg A.det : ℂ) := by
  refine ⟨Complex.log_re A.det, Complex.log_im A.det, ?_⟩
  apply Complex.ext
  · simp [complexLogDet, Complex.log_re]
  · simp [complexLogDet, Complex.log_im]

/-- Complex logarithmic derivative of `det (conjPairEvolution E Γ t ℏ)` with respect to `t`
retains the full energy-phase rate `-2 i E / ℏ` even though `log ‖det U‖ = 0`. -/
theorem conjPairEvolution_det_logDeriv (E Γ t ℏ : ℝ) :
    logDeriv (fun s => (conjPairEvolution E Γ s ℏ).det) t =
      -2 * Complex.I * ((E / ℏ : ℝ) : ℂ) := by
  have hfun : (fun s : ℝ => (conjPairEvolution E Γ s ℏ).det) =
      fun s : ℝ => Complex.exp (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ) * (s : ℂ)) := by
    ext s
    rw [conjPairEvolution_det]
    congr 1
    push_cast
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ => -2 * Complex.I * ((E / ℏ : ℝ) : ℂ) * (s : ℂ))
      (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ))
  have hdet : HasDerivAt
      (fun s : ℝ => Complex.exp (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ) * (s : ℂ)))
      (Complex.exp (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ) * (t : ℂ)) *
        (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ))) t := by
    simpa [mul_comm] using hlin.cexp
  rw [logDeriv_apply, hdet.deriv]
  have hne : Complex.exp (-2 * Complex.I * ((E / ℏ : ℝ) : ℂ) * (t : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  field_simp [hne]

/-- Real Berry connection `A(t) = i ⟨ψ(t), ψ'(t)⟩` for a normalized state curve `ψ`. -/
def berryConnection {n : ℕ} (ψ ψ' : Fin n → ℂ) : ℂ :=
  Complex.I * (star ψ ⬝ᵥ ψ')

/-- For any normalized differentiable state curve `ψ : ℝ → Fin n → ℂ` (`star ψ ⬝ᵥ ψ = 1`),
`berryConnection (ψ t) ψ'` has zero imaginary part (purely real `U(1)` connection), and
the corresponding Berry holonomy `exp (i γ)` lies on the unit circle. -/
theorem berryConnection_real_and_unit_holonomy {n : ℕ}
    {ψ : ℝ → Fin n → ℂ} {ψ' : Fin n → ℂ} {t : ℝ}
    (hnorm : ∀ s : ℝ, star (ψ s) ⬝ᵥ ψ s = 1)
    (hderiv : HasDerivAt ψ ψ' t) :
    (berryConnection (ψ t) ψ').im = 0 ∧
    berryConnection (ψ t) ψ' = ((-(star (ψ t) ⬝ᵥ ψ').im : ℝ) : ℂ) ∧
    (∀ γ : ℝ, ‖Complex.exp (Complex.I * (γ : ℂ))‖ = 1) := by
  have hdot : HasDerivAt (fun s => star (ψ s) ⬝ᵥ ψ s)
      (star ψ' ⬝ᵥ ψ t + star (ψ t) ⬝ᵥ ψ') t := by
    have hcomp : ∀ i : Fin n, HasDerivAt (fun s => star (ψ s i) * ψ s i)
        (star (ψ' i) * ψ t i + star (ψ t i) * ψ' i) t := by
      intro i
      have hi : HasDerivAt (fun s => ψ s i) (ψ' i) t := (hasDerivAt_pi.mp hderiv) i
      have hstar : HasDerivAt (fun s => star (ψ s i)) (star (ψ' i)) t := hi.star
      exact hstar.mul hi
    have hsum := HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hcomp i
    convert hsum using 1
    · ext s; simp [dotProduct]
    · simp [dotProduct, Finset.sum_add_distrib]
  have hconst : HasDerivAt (fun s : ℝ => star (ψ s) ⬝ᵥ ψ s) 0 t := by
    have hfun : (fun s : ℝ => star (ψ s) ⬝ᵥ ψ s) = fun _ => (1 : ℂ) := funext hnorm
    rw [hfun]
    exact hasDerivAt_const t (1 : ℂ)
  have hzero : star ψ' ⬝ᵥ ψ t + star (ψ t) ⬝ᵥ ψ' = 0 := hdot.unique hconst
  have hconj : star ψ' ⬝ᵥ ψ t = starRingEnd ℂ (star (ψ t) ⬝ᵥ ψ') := by
    simp only [dotProduct, Pi.star_apply, map_sum, map_mul, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_conj, mul_comm]
  rw [hconj] at hzero
  have hre : (star (ψ t) ⬝ᵥ ψ').re = 0 := by
    have hre0 := congrArg Complex.re hzero
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre0
    linarith
  have him : (berryConnection (ψ t) ψ').im = 0 := by
    unfold berryConnection
    simp [Complex.mul_im, Complex.I_re, Complex.I_im, hre]
  have heq : berryConnection (ψ t) ψ' = ((-(star (ψ t) ⬝ᵥ ψ').im : ℝ) : ℂ) := by
    apply Complex.ext
    · unfold berryConnection
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    · simp [him]
  refine ⟨him, heq, fun γ => ?_⟩
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

end ComplexLogDetAndBerryPhase

end InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge
