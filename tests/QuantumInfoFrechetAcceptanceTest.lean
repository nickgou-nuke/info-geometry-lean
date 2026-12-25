/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.QuantumInfoFrechetCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# M3b Acceptance Tests: Quantum Information Fréchet Calculus

Black-box acceptance tests for `InfoGeometry.Analysis.QuantumInfoFrechetCalculus` on concrete
noncommutative operator carriers (`Matrix (Fin 2) (Fin 2) ℝ`, `Matrix (Fin 2) (Fin 2) ℂ`,
`SouriauOnsagerBKM.FiniteOperatorAlgebra 2`, and `KuboMoriBogoliubov.FaithfulDensityState (Fin 2)`),
exercising noncommutative Duhamel/log Fréchet witnesses, cyclic trace collapse, Bregman divergence
derivatives and Gibbs stationarity, `g_BKM`/`g_BKM⁻¹` Legendre duality, `bkmParaSymp`, Darboux
symplectic pairing, Weyl-gauge and horizontal BKM bridge, Cartan Fisher–Rao collapse & Peirce
pinching contraction, pure-projector `t = 0` resolvent pole divergence, smooth interior Helmholtz
free-energy dissipation, and `#print axioms` / `Lean.collectAxioms` kernel cleanliness.
-/

noncomputable section

namespace QuantumInfoFrechetAcceptanceTest

open Matrix Filter
open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.Analysis.QuantumInfoFrechetCalculus
open InfoGeometry.OperatorAlgebra
open InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
open InfoGeometry.OperatorAlgebra.PeirceTowerBKMPetzContraction
open InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce
open InfoGeometry.ModularForms.OperatorSiegel
open InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix
open KuboMoriBogoliubov
open SouriauOnsagerBKM

open scoped Matrix.Norms.Operator Topology

private abbrev Mat2C := Matrix (Fin 2) (Fin 2) ℂ

private lemma mat2C_entry_norm_le (x : Mat2C) (i j : Fin 2) : ‖x i j‖ ≤ ‖x‖ := by
  have h1 : ‖x i j‖₊ ≤ ∑ k : Fin 2, ‖x i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖x i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j)
  have h2 : (∑ k : Fin 2, ‖x i k‖₊) ≤ ‖x‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun r => ∑ k : Fin 2, ‖x r k‖₊) (Finset.mem_univ i)
  exact NNReal.coe_le_coe.mpr (h1.trans h2)

private noncomputable def mat2CTrace : Mat2C →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    (Complex.reCLM.toLinearMap.comp ((Matrix.traceLinearMap (Fin 2) ℂ ℂ).restrictScalars ℝ))
    2
    (fun x => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Matrix.traceLinearMap_apply, ContinuousLinearMap.coe_coe, Complex.reCLM_apply,
        Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Real.norm_eq_abs]
      have h0 : |(x 0 0).re| ≤ ‖x‖ :=
        (Complex.abs_re_le_norm (x 0 0)).trans (mat2C_entry_norm_le x 0 0)
      have h1 : |(x 1 1).re| ≤ ‖x‖ :=
        (Complex.abs_re_le_norm (x 1 1)).trans (mat2C_entry_norm_le x 1 1)
      calc
        |(x 0 0).re + (x 1 1).re| ≤ |(x 0 0).re| + |(x 1 1).re| := abs_add_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add h0 h1
        _ = 2 * ‖x‖ := (two_mul _).symm)

private noncomputable def mat2CHalfTrace : Mat2C →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • mat2CTrace

private lemma mat2CTrace_cyc (x y : Mat2C) : mat2CTrace (x * y) = mat2CTrace (y * x) := by
  change (Matrix.trace (x * y)).re = (Matrix.trace (y * x)).re
  exact congrArg Complex.re (Matrix.trace_mul_comm x y)

private lemma mat2CHalfTrace_cyc (x y : Mat2C) : mat2CHalfTrace (x * y) = mat2CHalfTrace (y * x) := by
  simp only [mat2CHalfTrace, smul_apply, mat2CTrace_cyc]

private lemma mat2CTrace_star_mul_self_nonneg (x : Mat2C) : 0 ≤ mat2CTrace (star x * x) := by
  change 0 ≤ (Matrix.trace (star x * x)).re
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [Matrix.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact add_nonneg (mul_self_nonneg (x j i).re) (by rw [neg_mul, neg_neg]; exact mul_self_nonneg (x j i).im)

private lemma norm_mat2C_e01_smul (c : ℝ) :
    ‖(c • !![(0 : ℂ), 1; 0, 0] : Mat2C)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1nn : ‖(!![(0 : ℂ), 1; 0, 0] : Mat2C)‖₊ = 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    simp [Fin.univ_succ]
  have h1 : ‖(!![(0 : ℂ), 1; 0, 0] : Mat2C)‖ = 1 := by
    simpa using congrArg NNReal.toReal h1nn
  rw [h1, mul_one]

private lemma norm_mat2C_swap_smul (c : ℝ) :
    ‖(c • !![(0 : ℂ), 1; 1, 0] : Mat2C)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1nn : ‖(!![(0 : ℂ), 1; 1, 0] : Mat2C)‖₊ = 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    simp [Fin.univ_succ]
  have h1 : ‖(!![(0 : ℂ), 1; 1, 0] : Mat2C)‖ = 1 := by
    simpa using congrArg NNReal.toReal h1nn
  rw [h1, mul_one]

private lemma one_fourth_lt_log_two : (1 / 4 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

/-! ## 1. Noncommutative Duhamel / `logFDeriv` Witnesses & Trace Collapse -/

theorem m3b_duhamel_log_witnesses_and_trace_collapse :
    (∃ H X : Matrix (Fin 2) (Fin 2) ℝ,
      H * X ≠ X * H ∧
      duhamelDerivative H X = X + (1 / 2 : ℝ) • H ∧
      duhamelDerivative H X ≠ NormedSpace.exp H * X ∧
      Matrix.trace (duhamelDerivative H X) = Matrix.trace (NormedSpace.exp H * X)) ∧
    (∃ ρ ρdot : Matrix (Fin 2) (Fin 2) ℝ,
      ‖ρ - 1‖ < 1 ∧
      ρ * ρdot ≠ ρdot * ρ ∧
      logFDeriv ρ ρdot ≠ Ring.inverse ρ * ρdot ∧
      Matrix.trace (logFDeriv ρ ρdot) = Matrix.trace (Ring.inverse ρ * ρdot)) ∧
    (let H : Mat2C := !![(0 : ℂ), Complex.I; 0, 0]
     let X : Mat2C := !![(1 : ℂ), 0; 0, 0]
     H * X ≠ X * H ∧
     mat2CTrace (duhamelDerivative H X) = mat2CTrace (NormedSpace.exp H * X)) := by
  have hD := duhamelDerivative_strict_noncomm_witness
  have hL := logFDeriv_strict_noncomm_witness
  refine ⟨⟨_, _, hD.1, hD.2.1, hD.2.2.2.1, hD.2.2.2.2⟩,
    ⟨_, _, hL.1, hL.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2⟩, ?_⟩
  intro H X
  refine ⟨?_, trace_duhamelDerivative_eq mat2CTrace mat2CTrace_cyc H X⟩
  intro h
  have h01 := congrArg (fun M : Mat2C => M 0 1) h
  simp [H, X, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact Complex.I_ne_zero h01.symm

/-! ## 2. Bregman Divergence, Gibbs Stationarity, `g_BKM`/`g_BKM⁻¹` Duality & Symplectic Forms -/

theorem m3b_bregman_gibbs_duality_and_symp :
    let N : Mat2C := (1 / 4 : ℝ) • !![(0 : ℂ), 1; 0, 0]
    let ρ : Mat2C := 1 + N
    let Hσ : Mat2C := (1 / 4 : ℝ) • !![(0 : ℂ), 1; 0, 0]
    let δρ : Mat2C := !![(1 : ℂ), 0; 0, -1]
    let A₁ : Mat2C := !![(1 : ℂ), 0; 0, 0]
    let A₂ : Mat2C := !![(0 : ℂ), 1; 1, 0]
    (Hσ * δρ ≠ δρ * Hσ) ∧
    HasFDerivAt (fun x : Mat2C => bregmanDiv mat2CHalfTrace x Hσ)
      (mat2CHalfTrace.comp (ContinuousLinearMap.mul ℝ Mat2C (NormedSpace.log ρ + 1 - Hσ))) ρ ∧
    (fderiv ℝ (fun x => bregmanDiv mat2CHalfTrace x Hσ)
        ((mat2CHalfTrace (NormedSpace.exp Hσ))⁻¹ • NormedSpace.exp Hσ) δρ = 0 ∧
      fderiv ℝ (fun H => bregmanDiv mat2CHalfTrace
        ((mat2CHalfTrace (NormedSpace.exp Hσ))⁻¹ • NormedSpace.exp Hσ) H) Hσ A₁ = 0) ∧
    (gBKM mat2CHalfTrace (NormedSpace.exp Hσ) (duhamelDerivative Hσ A₁) (duhamelDerivative Hσ A₂) =
      gBKMInv mat2CHalfTrace Hσ A₁ A₂) ∧
    (gBKMInv mat2CHalfTrace (NormedSpace.log ρ) (logFDeriv ρ δρ) (logFDeriv ρ A₂) =
      gBKM mat2CHalfTrace ρ δρ A₂) ∧
    (bkmParaSymp mat2CHalfTrace ρ (A₁, A₂) (δρ, A₁) =
      fderiv ℝ (fderiv ℝ (fun x : Mat2C => mat2CHalfTrace (NormedSpace.log x))) ρ δρ A₂ -
        fderiv ℝ (fderiv ℝ (fun x : Mat2C => mat2CHalfTrace (NormedSpace.log x))) ρ A₁ A₁) ∧
    (bregmanDarbouxSymp mat2CHalfTrace (A₁, A₂) (δρ, A₁) =
      gBKM mat2CHalfTrace (NormedSpace.exp Hσ) (duhamelDerivative Hσ A₁) A₁ -
        gBKM mat2CHalfTrace (NormedSpace.exp Hσ) (duhamelDerivative Hσ A₂) δρ) := by
  intro N ρ Hσ δρ A₁ A₂
  have hρ_ball : ‖ρ - 1‖ < 1 := by
    change ‖(1 + N) - 1‖ < 1
    rw [add_sub_cancel_left]
    change ‖((1 / 4 : ℝ) • !![(0 : ℂ), 1; 0, 0] : Mat2C)‖ < 1
    rw [norm_mat2C_e01_smul]
    norm_num
  have hHσ_norm : ‖Hσ‖ < Real.log 2 := by
    change ‖((1 / 4 : ℝ) • !![(0 : ℂ), 1; 0, 0] : Mat2C)‖ < Real.log 2
    rw [norm_mat2C_e01_smul]
    norm_num [abs_of_pos]
    exact one_fourth_lt_log_two
  have hHσ2 : Hσ * Hσ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Hσ, Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp_Hσ : NormedSpace.exp Hσ = 1 + Hσ := by
    let +nondep : NormedAlgebra ℚ Mat2C := .restrictScalars ℚ ℝ Mat2C
    have hexp_eq : NormedSpace.exp Hσ = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • Hσ ^ n := by
      rw [NormedSpace.exp_eq_tsum (𝔸 := Mat2C) (𝕂 := ℝ)]
    have hsum : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • Hσ ^ n :=
      NormedSpace.expSeries_summable' Hσ
    have htail : ∀ n : ℕ, Hσ ^ (n + 2) = 0 := by
      intro n
      rw [pow_add, sq, hHσ2, mul_zero]
    rw [hexp_eq, ← hsum.sum_add_tsum_nat_add 2]
    have hzero : (∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • Hσ ^ (n + 2)) = 0 := by
      have : (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ • Hσ ^ (n + 2)) = fun _ => 0 := by
        funext n; rw [htail n, smul_zero]
      rw [this]
      exact tsum_zero
    rw [hzero, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hτ_exp : mat2CHalfTrace (NormedSpace.exp Hσ) = 1 := by
    rw [hexp_Hσ]
    change (1 / 2 : ℝ) * (Matrix.trace (1 + Hσ)).re = 1
    simp [Hσ, Complex.real_smul, Matrix.trace, Matrix.diag]
    norm_num
  have hpos : 0 < mat2CHalfTrace (NormedSpace.exp Hσ) := by rw [hτ_exp]; norm_num
  have hsmall : ‖Hσ - normPsi mat2CHalfTrace Hσ • (1 : Mat2C)‖ < Real.log 2 := by
    have hpsi : normPsi mat2CHalfTrace Hσ = 0 := by
      change Real.log ((1 / 2 : ℝ) * (Matrix.trace (NormedSpace.exp Hσ)).re) = 0
      rw [hexp_Hσ]
      simp [Hσ, Complex.real_smul, Matrix.trace, Matrix.diag]
      norm_num
    rw [hpsi, zero_smul, sub_zero]
    exact hHσ_norm
  have htr_δρ : mat2CHalfTrace δρ = 0 := by
    change (1 / 2 : ℝ) * (Matrix.trace δρ).re = 0
    simp [δρ, Matrix.trace, Matrix.diag]
  have hstat := bregmanDiv_stationary_at_gibbs mat2CHalfTrace mat2CHalfTrace_cyc hpos hsmall
  have hdual := gBKM_gBKMInv_legendre_duality mat2CHalfTrace mat2CHalfTrace_cyc
  have hsymp := bkmParaSymp_from_traceLogHessian mat2CHalfTrace mat2CHalfTrace_cyc hρ_ball (A₁, A₂) (δρ, A₁)
  have hdarb := bregmanDarbouxSymp_eq_gBKM mat2CHalfTrace mat2CHalfTrace_cyc hHσ_norm (A₁, A₂) (δρ, A₁)
  refine ⟨?_, hasFDerivAt_bregmanDiv_left mat2CHalfTrace mat2CHalfTrace_cyc hρ_ball Hσ,
    ⟨hstat.1 δρ htr_δρ, hstat.2 A₁⟩,
    hdual.1 hHσ_norm A₁ A₂,
    hdual.2.1 hρ_ball δρ A₂,
    hsymp.1,
    hdarb⟩
  intro h
  have h01 := congrArg (fun M : Mat2C => M 0 1) h
  simp [Hσ, δρ, Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-! ## 3. Weyl-Gauge Horizontal Bridge, `paraSymp` Witness & Spectral Cartan Collapse -/

private def mat2CPartition : ThreePeircePartition Mat2C where
  P₁ := !![(1 : ℂ), 0; 0, 0]
  P₂ := !![(0 : ℂ), 0; 0, 1]
  P₃ := 0
  idem₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  idem₂ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  idem₃ := by simp
  orth₁₂ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  orth₂₁ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  orth₁₃ := by simp
  orth₃₁ := by simp
  orth₂₃ := by simp
  orth₃₂ := by simp
  sum_one := by ext i j; fin_cases i <;> fin_cases j <;> simp

private def unnormD : UnnormalizedDensityOperator 2 :=
  weylScale ⟨(1 : FiniteOperatorAlgebra 2), isStrictlyPositive_one⟩ (Real.log 3)

private lemma cfc_rpow_one_base (s : ℝ) :
    CFC.rpow (1 : FiniteOperatorAlgebra 2) s = 1 := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real (isStrictlyPositive_one : IsStrictlyPositive (1 : FiniteOperatorAlgebra 2)).nonneg]
  have hcongr : cfc (fun x : ℝ => x ^ s) (1 : FiniteOperatorAlgebra 2) =
      cfc (fun _ : ℝ => (1 : ℝ)) (1 : FiniteOperatorAlgebra 2) := by
    refine cfc_congr fun x hx => ?_
    have hx1 : x = 1 := by
      by_contra hne
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hx
      apply hx
      have hne' : x - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hsm : ∀ (r : ℝ) (T : FiniteOperatorAlgebra 2), r • T = (r : ℂ) • T := fun r T => by
        ext v; rfl
      have hsc : (x : ℂ) * (((x - 1)⁻¹ : ℝ) : ℂ) - (((x - 1)⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_one]
        congr 1
        field_simp [hne']
      let u : (FiniteOperatorAlgebra 2)ˣ :=
        { val := (x : ℂ) • (1 : FiniteOperatorAlgebra 2) - 1
          inv := (((x - 1)⁻¹ : ℝ) : ℂ) • (1 : FiniteOperatorAlgebra 2)
          val_inv := by
            apply ContinuousLinearMap.ext
            intro v
            apply PiLp.ext
            intro i
            simp only [mul_apply_eq_comp, sub_apply,
              smul_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            calc ((x : ℂ) * ((((x - 1)⁻¹ : ℝ) : ℂ) * v i) - (((x - 1)⁻¹ : ℝ) : ℂ) * v i)
                = ((x : ℂ) * (((x - 1)⁻¹ : ℝ) : ℂ) - (((x - 1)⁻¹ : ℝ) : ℂ)) * v i := by ring
              _ = 1 * v i := by rw [hsc]
              _ = v i := one_mul _
          inv_val := by
            apply ContinuousLinearMap.ext
            intro v
            apply PiLp.ext
            intro i
            simp only [mul_apply_eq_comp, sub_apply,
              smul_apply, one_apply_eq_self, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
            calc (((x - 1)⁻¹ : ℝ) : ℂ) * ((x : ℂ) * v i - v i)
                = ((x : ℂ) * (((x - 1)⁻¹ : ℝ) : ℂ) - (((x - 1)⁻¹ : ℝ) : ℂ)) * v i := by ring
              _ = 1 * v i := by rw [hsc]
              _ = v i := one_mul _ }
      change IsUnit (x • (1 : FiniteOperatorAlgebra 2) - 1)
      rw [hsm x 1]
      exact ⟨u, rfl⟩
    rw [hx1, Real.one_rpow]
  exact hcongr.trans (cfc_const_one ℝ 1)

private lemma unnormD_continuous_rpow : Continuous unnormD.rpow := by
  refine continuous_rpow_weylScale ⟨(1 : FiniteOperatorAlgebra 2), isStrictlyPositive_one⟩
    (Real.log 3) ?_
  have hfun : (⟨(1 : FiniteOperatorAlgebra 2), isStrictlyPositive_one⟩ :
      UnnormalizedDensityOperator 2).rpow = fun _ : ℝ => (1 : FiniteOperatorAlgebra 2) := by
    funext s
    exact cfc_rpow_one_base s
  rw [hfun]
  exact continuous_const

private lemma unnormD_norm_continuous_rpow : Continuous unnormD.normalize.rpow := by
  have hpos := finiteOperatorTrace_unnormalized_pos unnormD
  have hfun : unnormD.normalize.rpow =
      fun s : ℝ => ((finiteOperatorTrace unnormD.rho).re ^ (-s)) • unnormD.rpow s := by
    funext s
    unfold FaithfulDensityOperator.rpow UnnormalizedDensityOperator.normalize
    change CFC.rpow ((finiteOperatorTrace unnormD.rho).re⁻¹ • unnormD.rho) s = _
    rw [rpow_smul_pos unnormD.rho unnormD.strictlyPositive (inv_pos.mpr hpos.1) s,
      Real.inv_rpow hpos.1.le, Real.rpow_neg hpos.1.le]
    rfl
  rw [hfun]
  have h1 : Continuous (fun s : ℝ => (finiteOperatorTrace unnormD.rho).re ^ (-s)) := by
    fun_prop (disch := exact hpos.1.ne')
  exact h1.smul unnormD_continuous_rpow

theorem m3b_cone_weyl_horizontal_and_spectral_pinch :
    let ρ : Mat2C := 1 + (1 / 4 : ℝ) • !![(0 : ℂ), 1; 0, 0]
    let u : Mat2Cˣ := 1
    let V₁ : Mat2C := !![(0 : ℂ), 1; 0, 0]
    let V₂ : Mat2C := !![(0 : ℂ), 0; 1, 0]
    let Xop : FiniteOperatorAlgebra 2 := matrixOp V₁
    let Yop : FiniteOperatorAlgebra 2 := matrixOp V₂
    let I₂ : Mat2C := Complex.I • (1 : Mat2C)
    let state : FaithfulDensityState (Fin 2) :=
      { eigenvalues := ![1 / 3, 2 / 3]
        p_pos := fun i => by fin_cases i <;> norm_num
        p_sum := by simp [Fin.sum_univ_two]; norm_num }
    (fderiv ℝ (conePhi mat2CTrace) ρ V₁ = mat2CTrace (NormedSpace.log ρ * V₁)) ∧
    (mat2CTrace (Ring.inverse (Real.exp (2 : ℝ) • (u : Mat2C)) * (Real.exp (2 : ℝ) • V₁) *
        Ring.inverse (Real.exp (2 : ℝ) • (u : Mat2C)) * (Real.exp (2 : ℝ) • V₂)) =
      mat2CTrace (Ring.inverse (u : Mat2C) * V₁ * Ring.inverse (u : Mat2C) * V₂)) ∧
    (expNPlus mat2CPartition V₁ * expNPlus mat2CPartition (-V₁) = 1) ∧
    (bkmParaSymp mat2CTrace 1 (V₁, star V₁) (I₂ * V₁, star (I₂ * V₁)) =
      -((2 : ℤ) • mat2CTrace (I₂ * (V₁ * star V₁)))) ∧
    (unnormD.uncenteredBkmRealBilinForm unnormD_continuous_rpow
        (weylHorizontalProj unnormD Xop) (weylHorizontalProj unnormD Yop) /
        (finiteOperatorTrace unnormD.rho).re =
      unnormD.normalize.bkmRealBilinForm unnormD_norm_continuous_rpow
        (weylHorizontalProj unnormD Xop) (weylHorizontalProj unnormD Yop)) ∧
    (bkmTangentMetric state ((blockPeircePartition (fun i : Fin 2 => i)).pinch V₁) ≤
      bkmTangentMetric state V₁) ∧
    (bkmTangentMetric state (Matrix.diagonal ![1, Complex.I]) =
      ∑ i : Fin 2, ‖(![1, Complex.I] : Fin 2 → ℂ) i‖ ^ 2 / state.eigenvalues i) := by
  intro ρ u V₁ V₂ Xop Yop I₂ state
  have hρ_ball : ‖ρ - 1‖ < 1 := by
    change ‖(1 + (1 / 4 : ℝ) • !![(0 : ℂ), 1; 0, 0]) - 1‖ < 1
    rw [add_sub_cancel_left, norm_mat2C_e01_smul]
    norm_num
  have hcone := cone_weyl_gauge_and_horizontal_bridge mat2CTrace mat2CTrace_cyc
    hρ_ball u (by norm_num : (3 : ℝ) ≠ 0) 2 1 V₁ V₂ V₁ mat2CPartition V₁
  have hI₂ : star I₂ = -I₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [I₂, Matrix.star_apply]
  have hpos := finiteOperatorTrace_unnormalized_pos unnormD
  have htr_eq : finiteOperatorTrace unnormD.rho = ((finiteOperatorTrace unnormD.rho).re : ℂ) :=
    Complex.ext rfl hpos.2
  have h_norm : unnormD.normalize.rho = (finiteOperatorTrace unnormD.rho)⁻¹ • unnormD.rho := by
    change (finiteOperatorTrace unnormD.rho).re⁻¹ • unnormD.rho =
      (finiteOperatorTrace unnormD.rho)⁻¹ • unnormD.rho
    rw [htr_eq, ← Complex.ofReal_inv]
    rfl
  have hpara := paraSymp_star_witness_and_horizontal_bkm mat2CTrace mat2CTrace_cyc hI₂ V₁
    unnormD unnormD_continuous_rpow unnormD.normalize h_norm unnormD_norm_continuous_rpow Xop Yop
  have hspec := spectral_bkm_pinch_and_cartan_fisher_collapse state (fun i : Fin 2 => i)
    V₁ ![1, Complex.I]
  exact ⟨hcone.1, hcone.2.2.1, hcone.2.2.2.2, hpara.1, hpara.2, hspec.1, hspec.2⟩

/-! ## 4. Pure-Projector `t = 0` Resolvent Pole vs. Interior Metriplectic Free-Energy Flow -/

private lemma mat2C_norm_star_le (x : Mat2C) : ‖star x‖ ≤ 2 * ‖x‖ := by
  have hnn : ‖star x‖₊ ≤ 2 * ‖x‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le fun i _ => ?_
    rw [Fin.sum_univ_two]
    have h0 : ‖(star x) i 0‖₊ ≤ ‖x‖₊ := by
      change ‖star (x 0 i)‖₊ ≤ ‖x‖₊
      rw [nnNorm_star]
      exact NNReal.coe_le_coe.mp (mat2C_entry_norm_le x 0 i)
    have h1 : ‖(star x) i 1‖₊ ≤ ‖x‖₊ := by
      change ‖star (x 1 i)‖₊ ≤ ‖x‖₊
      rw [nnNorm_star]
      exact NNReal.coe_le_coe.mp (mat2C_entry_norm_le x 1 i)
    calc ‖(star x) i 0‖₊ + ‖(star x) i 1‖₊ ≤ ‖x‖₊ + ‖x‖₊ := add_le_add h0 h1
      _ = 2 * ‖x‖₊ := by ring
  exact NNReal.coe_le_coe.mpr hnn

private lemma mat2C_freeEnergy_dissipation_aux
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
    [StarRing A] [StarModule ℝ A]
    (hstar_cont : Continuous (star : A → A))
    (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (hpos : ∀ x : A, 0 ≤ τ (star x * x))
    (H' : A) (β : ℝ) {ρ : A} (hρ : ‖ρ - 1‖ < 1)
    (hH' : star H' = H') (hρ_star : star ρ = ρ) :
    let G := H' + β⁻¹ • (NormedSpace.log ρ + 1)
    let gradF := -duhamelDerivative (NormedSpace.log ρ) G
    fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKMInv τ (NormedSpace.log ρ) G G ∧
      fderiv ℝ (freeEnergy τ H' β) ρ gradF ≤ 0 ∧
      (‖NormedSpace.log ρ‖ < Real.log 2 →
        fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKM τ ρ gradF gradF ∧
          -gBKM τ ρ gradF gradF ≤ 0) :=
  let : ContinuousStar A := ⟨hstar_cont⟩
  freeEnergy_metriplectic_dissipation τ hcyc hpos H' β hρ hH' hρ_star

private lemma mat2C_continuous_star :
    @Continuous Mat2C Mat2C
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      star := by
  let := Matrix.linftyOpNormedAddCommGroup (m := Fin 2) (n := Fin 2) (α := ℂ)
  let starHom : Mat2C →+ Mat2C :=
    { toFun := star
      map_zero' := star_zero _
      map_add' := star_add }
  exact AddMonoidHomClass.continuous_of_bound starHom 2 mat2C_norm_star_le

theorem m3b_pure_projector_pole_and_free_energy_dissipation :
    let P : Mat2C := !![(1 : ℂ), 0; 0, 0]
    let H₀ : Mat2C := (1 / 4 : ℝ) • !![(0 : ℂ), 1; 1, 0]
    let ρ : Mat2C := NormedSpace.exp H₀
    let H' : Mat2C := !![(1 : ℂ), 0; 0, -1]
    let G := H' + (2 : ℝ)⁻¹ • (NormedSpace.log ρ + 1)
    let gradF := -duhamelDerivative (NormedSpace.log ρ) G
    (Tendsto (fun t : ℝ => ‖Ring.inverse (P + t • (1 : Mat2C))‖) (𝓝[>] 0) atTop ∧
     Tendsto (fun ε : ℝ => InfoGeometry.Analysis.logDividedDifference (0 + ε) (0 + ε))
       (𝓝[>] 0) atTop) ∧
    (H₀ * H' ≠ H' * H₀) ∧
    (fderiv ℝ (freeEnergy mat2CTrace H' 2) ρ gradF = -gBKMInv mat2CTrace (NormedSpace.log ρ) G G ∧
     fderiv ℝ (freeEnergy mat2CTrace H' 2) ρ gradF ≤ 0 ∧
     fderiv ℝ (freeEnergy mat2CTrace H' 2) ρ gradF = -gBKM mat2CTrace ρ gradF gradF ∧
     -gBKM mat2CTrace ρ gradF gradF ≤ 0) := by
  intro P H₀ ρ H' G gradF
  have hP_idem : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_ne : P ≠ 1 := by
    intro h
    have h11 := congrArg (fun M : Mat2C => M 1 1) h
    simp [P] at h11
  have hH₀_norm : ‖H₀‖ < Real.log 2 := by
    change ‖((1 / 4 : ℝ) • !![(0 : ℂ), 1; 1, 0] : Mat2C)‖ < Real.log 2
    rw [norm_mat2C_swap_smul]
    norm_num [abs_of_pos]
    exact one_fourth_lt_log_two
  have hρ_ball : ‖ρ - 1‖ < 1 := norm_exp_sub_one_lt_one_of_norm_lt_log_two hH₀_norm
  have hH₀_star : star H₀ = H₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H₀, Complex.real_smul, Matrix.star_apply]
  have hρ_star : star ρ = ρ := by
    let +nondep : NormedAlgebra ℚ Mat2C := .restrictScalars ℚ ℝ Mat2C
    change star (NormedSpace.exp H₀) = NormedSpace.exp H₀
    rw [NormedSpace.star_exp, hH₀_star]
  have hH'_star : star H' = H' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H', Matrix.star_apply]
  have hlog_norm : ‖NormedSpace.log ρ‖ < Real.log 2 := by
    have hlog_eq : NormedSpace.log ρ = H₀ := by
      let +nondep : NormedAlgebra ℚ Mat2C := .restrictScalars ℚ ℝ Mat2C
      exact log_exp_of_norm_lt_log_two hH₀_norm
    rw [hlog_eq]
    exact hH₀_norm
  have hdiss := mat2C_freeEnergy_dissipation_aux mat2C_continuous_star
    mat2CTrace mat2CTrace_cyc mat2CTrace_star_mul_self_nonneg H' 2 hρ_ball hH'_star hρ_star
  refine ⟨tendsto_norm_ringInverse_projector_atTop hP_idem hP_ne, ?_,
    hdiss.1, hdiss.2.1, (hdiss.2.2 hlog_norm).1, (hdiss.2.2 hlog_norm).2⟩
  intro h
  have h01 := congrArg (fun M : Mat2C => M 0 1) h
  simp [H₀, H', Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-! ## 5. Kernel Axiom Audit -/

#print axioms m3b_duhamel_log_witnesses_and_trace_collapse
#print axioms m3b_bregman_gibbs_duality_and_symp
#print axioms m3b_cone_weyl_horizontal_and_spectral_pinch
#print axioms m3b_pure_projector_pole_and_free_energy_dissipation

#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.duhamelDerivative_strict_noncomm_witness
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.logFDeriv_strict_noncomm_witness
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.trace_duhamelDerivative_eq
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.hasFDerivAt_bregmanDiv_left
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.bregmanDiv_stationary_at_gibbs
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.gBKM_gBKMInv_legendre_duality
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.bkmParaSymp_from_traceLogHessian
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.bregmanDarbouxSymp_eq_gBKM
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.cone_weyl_gauge_and_horizontal_bridge
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.paraSymp_star_witness_and_horizontal_bkm
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.spectral_bkm_pinch_and_cartan_fisher_collapse
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.tendsto_norm_ringInverse_projector_atTop
#print axioms InfoGeometry.Analysis.QuantumInfoFrechetCalculus.freeEnergy_metriplectic_dissipation

run_cmd do
  let prefixes : Array Lean.Name := #[
    `QuantumInfoFrechetAcceptanceTest,
    `InfoGeometry.Analysis.QuantumInfoFrechetCalculus]
  let env ← Lean.getEnv
  let names := env.constants.fold (init := #[]) fun acc name info =>
    if name.isInternal || name.hasMacroScopes || !prefixes.any (·.isPrefixOf name) then acc
    else match info with
      | .thmInfo _ => acc.push name
      | _ => acc
  if names.size < 35 then
    throwError "Expected at least 35 named theorems in M3b and acceptance test, found {names.size}"
  for name in names do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  Lean.logInfo m!"QuantumInfoFrechetAcceptanceTest axiom audit passed for {names.size} named theorems."

end QuantumInfoFrechetAcceptanceTest

private theorem noncomm_witness_mat_2_Complex :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
