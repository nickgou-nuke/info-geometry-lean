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

end InfoGeometry.Physics.MannheimPseudoHermitianLogDetBridge
