/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.ComplexMatrixJacobi
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Finite-Matrix Log-Determinant Identities and Scalar Period Examples

This file proves matrix trace/determinant identities and explicit one-variable calculus
examples related to determinant connections and periods. It does not construct de Rham
cohomology groups or differential forms on `GL(2, ℂ)`:
1. The trace of a matrix commutator is zero, and the explicit periodic invertible curve
   `A(t) = diag(exp(i t), 1)` has log-form value `i`, complex period `2π i`, and real-part
   period zero. These are calculations for this curve; no global exactness claim for a
   determinant phase or magnitude is included.
2. The determinant-line curvature calculation is the finite-matrix identity
   `tr(dA + [A₁, A₂]) = tr(dA)`, together with a scalar logarithmic frame-shift identity.
3. A separate interval-integral theorem shows that a differentiable scalar potential with
   equal endpoint values has zero integral of its derivative under the stated regularity
   hypotheses.
-/

noncomputable section

namespace InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge

open Complex Matrix MeasureTheory intervalIntegral
open scoped Topology Matrix.Norms.L2Operator

/-! ## 1. Maurer–Cartan Flatness of `tr(A⁻¹ dA)` -/

section MaurerCartanFlatness

theorem maurerCartan_trace_commutator_zero {n : Type*} [Fintype n] [DecidableEq n]
    (ω₁ ω₂ : Matrix n n ℂ) :
    Matrix.trace (ω₁ * ω₂ - ω₂ * ω₁) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm ω₁ ω₂, sub_self]

theorem detBundle_curvature_trace_eq_abelian {n : Type*} [Fintype n] [DecidableEq n]
    (dA ω₁ ω₂ : Matrix n n ℂ) :
    Matrix.trace (dA + (ω₁ * ω₂ - ω₂ * ω₁)) = Matrix.trace dA := by
  rw [Matrix.trace_add, maurerCartan_trace_commutator_zero, add_zero]

private def gl2WitnessA : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def gl2WitnessB : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem gl2_noncomm_witness :
    gl2WitnessA * gl2WitnessB ≠ gl2WitnessB * gl2WitnessA := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
  norm_num [gl2WitnessA, gl2WitnessB, Matrix.mul_apply, Fin.sum_univ_two] at h00

end MaurerCartanFlatness

/-! ## 2. Concrete `H¹_dR(GL(2, ℂ); ℂ)` Winding-Period Witness -/

section WindingPeriodWitness

def windingLoop2 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (t : ℂ)), 0; 0, 1]

def windingLoop2Deriv (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * Complex.exp (Complex.I * (t : ℂ)), 0; 0, 0]

theorem windingLoop2_periodic (t : ℝ) :
    windingLoop2 (t + 2 * Real.pi) = windingLoop2 t := by
  unfold windingLoop2
  have hexp : Complex.exp (Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) := by
    have hadd : Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hexp]

theorem windingLoop2_isUnit (t : ℝ) : IsUnit (windingLoop2 t) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  unfold windingLoop2
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero]
  exact (Complex.exp_ne_zero _).isUnit

theorem windingLoop2_inv (t : ℝ) :
    (windingLoop2 t)⁻¹ = !![Complex.exp (-Complex.I * (t : ℂ)), 0; 0, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [windingLoop2, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]

theorem windingLoop2_hasDerivAt_entries (t : ℝ) :
    ∀ i j : Fin 2, HasDerivAt (fun s : ℝ => windingLoop2 s i j) (windingLoop2Deriv t i j) t := by
  intro i j
  have h00 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    have hlin : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using hlin.cexp
  fin_cases i <;> fin_cases j
  · simpa [windingLoop2, windingLoop2Deriv] using h00
  · simpa [windingLoop2, windingLoop2Deriv] using hasDerivAt_const t (0 : ℂ)
  · simpa [windingLoop2, windingLoop2Deriv] using hasDerivAt_const t (0 : ℂ)
  · simpa [windingLoop2, windingLoop2Deriv] using hasDerivAt_const t (1 : ℂ)

theorem windingLoop2_logForm_eq_I (t : ℝ) :
    Matrix.trace ((windingLoop2 t)⁻¹ * windingLoop2Deriv t) = Complex.I := by
  rw [windingLoop2_inv]
  simp only [windingLoop2Deriv, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero]
  calc
    Complex.exp (-Complex.I * (t : ℂ)) * (Complex.I * Complex.exp (Complex.I * (t : ℂ)))
      = Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ))) := by
          ring
    _ = Complex.I * 1 := by
          rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    _ = Complex.I := mul_one _

theorem windingLoop2_period_eq_two_pi_I :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace ((windingLoop2 t)⁻¹ * windingLoop2Deriv t)) =
      (2 * Real.pi : ℂ) * Complex.I := by
  simp only [windingLoop2_logForm_eq_I, intervalIntegral.integral_const, sub_zero,
    Complex.real_smul]
  push_cast
  ring

theorem windingLoop2_period_ne_zero :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace ((windingLoop2 t)⁻¹ * windingLoop2Deriv t)) ≠ 0 := by
  rw [windingLoop2_period_eq_two_pi_I]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

theorem windingLoop2_magnitude_period_eq_zero :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      (Matrix.trace ((windingLoop2 t)⁻¹ * windingLoop2Deriv t)).re) = 0 := by
  simp [windingLoop2_logForm_eq_I]

end WindingPeriodWitness

/-! ## 3. Local Kähler Log-Potential Shift and Global Entropy Exactness -/

section KahlerAndEntropyCohomology

theorem kahler_logPotential_frame_shift {f normSqS : ℝ} (hf : f ≠ 0) (hs : 0 < normSqS) :
    Real.log (f ^ 2 * normSqS) = Real.log normSqS + 2 * Real.log |f| := by
  have hsq : f ^ 2 = |f| ^ 2 := (sq_abs f).symm
  rw [hsq, Real.log_mul (pow_ne_zero 2 (abs_ne_zero.mpr hf)) hs.ne', Real.log_pow]
  push_cast
  ring

theorem exact_potential_closed_loop_integral_zero
    {S : ℝ → ℝ} {S' : ℝ → ℝ} {a b : ℝ}
    (hloop : S b = S a)
    (hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt S (S' t) t)
    (hint : IntervalIntegrable S' volume a b) :
    (∫ t in a..b, S' t) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hloop, sub_self]

end KahlerAndEntropyCohomology

/-! ## 4. Determinant Line Bundle Overlap Cocycle, Connection, and Berry Holonomy -/

section DetLineBundleOverlapAndHolonomy

theorem det_transition_cocycle {n : Type*} [Fintype n] [DecidableEq n]
    (g_ij g_jk g_ik : Matrix n n ℂ) (hcocycle : g_ij * g_jk = g_ik) :
    g_ij.det * g_jk.det = g_ik.det := by
  rw [← Matrix.det_mul, hcocycle]

theorem det_logDeriv_overlap_cocycle
    {n : Type*} [Fintype n] [DecidableEq n]
    {g_ij g_jk g_ik : ℝ → Matrix n n ℂ} {g_ij' g_jk' g_ik' : Matrix n n ℂ} {t : ℝ}
    (hij : HasDerivAt g_ij g_ij' t) (hjk : HasDerivAt g_jk g_jk' t)
    (hik : HasDerivAt g_ik g_ik' t)
    (uij : IsUnit (g_ij t)) (ujk : IsUnit (g_jk t)) (uik : IsUnit (g_ik t))
    (hcocycle : ∀ s, g_ij s * g_jk s = g_ik s) :
    Matrix.trace ((g_ik t)⁻¹ * g_ik') =
      Matrix.trace ((g_ij t)⁻¹ * g_ij') + Matrix.trace ((g_jk t)⁻¹ * g_jk') := by
  have hdet_deriv : ∀ {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ},
      HasDerivAt A A' t → IsUnit (A t) →
      HasDerivAt (fun s => (A s).det) ((A t).det * Matrix.trace ((A t)⁻¹ * A')) t := by
    intro A A' hA uA
    have hE (i j : n) : HasDerivAt (fun s => A s i j) (A' i j) t :=
      (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA
    exact InfoGeometry.Analysis.ComplexMatrixJacobi.hasDerivAt_det hE uA
  have hd_ij := hdet_deriv hij uij
  have hd_jk := hdet_deriv hjk ujk
  have hd_ik := hdet_deriv hik uik
  have hne_ij : (g_ij t).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (g_ij t)).mp uij |>.ne_zero
  have hne_jk : (g_jk t).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (g_jk t)).mp ujk |>.ne_zero
  have hne_ik : (g_ik t).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det (g_ik t)).mp uik |>.ne_zero
  have hmul_eq : (fun s => (g_ik s).det) = (fun s => (g_ij s).det * (g_jk s).det) := by
    ext s; rw [← Matrix.det_mul, hcocycle s]
  have hld_ik : logDeriv (fun s => (g_ik s).det) t = Matrix.trace ((g_ik t)⁻¹ * g_ik') := by
    rw [logDeriv_apply, hd_ik.deriv, mul_comm ((g_ik t).det), mul_div_cancel_right₀ _ hne_ik]
  have hld_ij : logDeriv (fun s => (g_ij s).det) t = Matrix.trace ((g_ij t)⁻¹ * g_ij') := by
    rw [logDeriv_apply, hd_ij.deriv, mul_comm ((g_ij t).det), mul_div_cancel_right₀ _ hne_ij]
  have hld_jk : logDeriv (fun s => (g_jk s).det) t = Matrix.trace ((g_jk t)⁻¹ * g_jk') := by
    rw [logDeriv_apply, hd_jk.deriv, mul_comm ((g_jk t).det), mul_div_cancel_right₀ _ hne_jk]
  have hd_mul : HasDerivAt (fun s => (g_ij s).det * (g_jk s).det)
      ((g_ij t).det * Matrix.trace ((g_ij t)⁻¹ * g_ij') * (g_jk t).det +
        (g_ij t).det * ((g_jk t).det * Matrix.trace ((g_jk t)⁻¹ * g_jk'))) t :=
    hd_ij.mul hd_jk
  have hmul_deriv : (g_ik t).det * Matrix.trace ((g_ik t)⁻¹ * g_ik') =
      (g_ij t).det * Matrix.trace ((g_ij t)⁻¹ * g_ij') * (g_jk t).det +
        (g_ij t).det * ((g_jk t).det * Matrix.trace ((g_jk t)⁻¹ * g_jk')) := by
    rw [← hd_ik.deriv, hmul_eq, hd_mul.deriv]
  have hdet_eq : (g_ik t).det = (g_ij t).det * (g_jk t).det := by
    rw [← Matrix.det_mul, hcocycle t]
  have hdiv := congrArg (fun x : ℂ => x / (g_ik t).det) hmul_deriv
  rw [mul_div_cancel_left₀ _ hne_ik] at hdiv
  rw [hdiv, hdet_eq]
  field_simp [hne_ij, hne_jk]

theorem detLine_connection_gauge_transform
    {n : Type*} [Fintype n] [DecidableEq n]
    (g Γ_i Γ_j dg : Matrix n n ℂ) (hg : IsUnit g)
    (hgauge : Γ_j = g⁻¹ * Γ_i * g + g⁻¹ * dg) :
    Matrix.trace Γ_j = Matrix.trace Γ_i + Matrix.trace (g⁻¹ * dg) := by
  rw [hgauge, Matrix.trace_add, Matrix.trace_mul_cycle g⁻¹ Γ_i g,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det g).mp hg), Matrix.one_mul]

theorem berry_det_holonomy_from_unitary_connection
    (a_int A_int : ℂ) (hunitary : a_int = -Complex.I * A_int) :
    Complex.exp (-a_int) = Complex.exp (Complex.I * A_int) := by
  rw [hunitary, neg_mul, neg_neg]

theorem berry_det_holonomy_gauge_invariant_of_integer_winding
    (a_i a_j : ℂ) (k : ℤ)
    (hshift : a_j = a_i + (2 * Real.pi * (k : ℂ)) * Complex.I) :
    Complex.exp (-a_j) = Complex.exp (-a_i) := by
  rw [hshift, neg_add, Complex.exp_add]
  have hneg : -(2 * Real.pi * (k : ℂ) * Complex.I) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hneg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

end DetLineBundleOverlapAndHolonomy

end InfoGeometry.Analysis.LogDetDeRhamCohomologyBridge
