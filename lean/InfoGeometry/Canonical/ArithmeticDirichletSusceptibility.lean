/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ArithmeticLogarithmicDerivation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArithmeticDirichletSusceptibility
open ArithmeticFunction ArithmeticLogarithmicDerivation
open scoped ArithmeticFunction zeta Moebius ComplexOrder LSeries.notation
open Complex LSeries

def complexSequence (f : ArithmeticFunction ℝ) : ℕ → ℂ := fun n => (f n : ℂ)
def mangoldtSequence : ℕ → ℂ := complexSequence Λ

theorem dilation_transform (f : ArithmeticFunction ℝ) (s : ℂ)
    (h : abscissaOfAbsConv (complexSequence f) < s.re) :
    LSeries (complexSequence (dilation f)) s = -deriv (LSeries (complexSequence f)) s := by
  rw [LSeries_deriv h, neg_neg]
  congr 1
  funext n
  simp [complexSequence, dilation_apply, logMul, ← Complex.natCast_log]

theorem arithmetic_zeta_log_derivative (s : ℂ) (hs : 1 < s.re) :
    LSeries (complexSequence ((μ : ArithmeticFunction ℝ) * dilation (ζ : ArithmeticFunction ℝ))) s =
      -deriv riemannZeta s / riemannZeta s := by
  rw [mangoldt_logarithmic_derivative]
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem mangoldt_abscissa_le_one : abscissaOfAbsConv mangoldtSequence ≤ (1 : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
  intro y hy
  exact ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp only [Complex.ofReal_re]; exact_mod_cast hy)

theorem mangoldt_susceptibility_derivative (s : ℂ) (hs : 1 < s.re) :
    HasDerivAt (LSeries mangoldtSequence) (-LSeries (logMul mangoldtSequence) s) s := by
  apply LSeries_hasDerivAt
  exact lt_of_le_of_lt mangoldt_abscissa_le_one (by exact_mod_cast hs)

def zetaMassieu (β : ℝ) : ℝ := Real.log (riemannZeta (β : ℂ)).re
def zetaMean (β : ℝ) : ℝ := (LSeries mangoldtSequence (β : ℂ)).re
def zetaSusceptibility (β : ℝ) : ℝ := (LSeries (logMul mangoldtSequence) (β : ℂ)).re

theorem zeta_mean_derivative (β : ℝ) (hβ : 1 < β) :
    HasDerivAt zetaMean (-zetaSusceptibility β) β := by
  have hh := (mangoldt_susceptibility_derivative (β : ℂ) (by simpa using hβ)).real_of_complex
  convert hh using 1 <;> rfl

theorem zeta_massieu_derivative (β : ℝ) (hβ : 1 < β) :
    HasDerivAt zetaMassieu (-zetaMean β) β := by
  have hs : 1 < (β : ℂ).re := by simpa using hβ
  have hne : (β : ℂ) ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hp := riemannZeta_re_pos_of_one_lt hβ
  have hi := riemannZeta_im_eq_zero_of_one_lt hβ
  have har : LSeries mangoldtSequence (β : ℂ) =
      -deriv riemannZeta (β : ℂ) / riemannZeta (β : ℂ) :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  have hmul := (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).mp har
  have hre := congrArg Complex.re hmul
  simp only [Complex.mul_re, hi, mul_zero, sub_zero, Complex.neg_re] at hre
  have hd := ((differentiableAt_riemannZeta hne).hasDerivAt.real_of_complex).log hp.ne'
  change HasDerivAt zetaMassieu _ β at hd
  convert hd using 1
  unfold zetaMean
  apply (eq_div_iff hp.ne').2
  linarith

theorem zeta_massieu_hessian (β : ℝ) (hβ : 1 < β) :
    HasDerivAt (deriv zetaMassieu) (zetaSusceptibility β) β := by
  have he : deriv zetaMassieu =ᶠ[nhds β] fun t => -zetaMean t := by
    filter_upwards [Ioi_mem_nhds hβ] with t ht
    exact (zeta_massieu_derivative t ht).deriv
  exact ((zeta_mean_derivative β hβ).neg.congr_of_eventuallyEq he).congr_deriv (neg_neg _)

theorem zeta_susceptibility_summable (β : ℝ) (hβ : 1 < β) :
    LSeriesSummable (logMul mangoldtSequence) (β : ℂ) := by
  apply LSeriesSummable_logMul_of_lt_re
  exact lt_of_le_of_lt mangoldt_abscissa_le_one (by exact_mod_cast (show 1 < (β : ℂ).re by simpa using hβ))

theorem logmangoldt_nonnegative (n : ℕ) : 0 ≤ logMul mangoldtSequence n := by
  rw [logMul, ← Complex.natCast_log]
  exact mul_nonneg (by exact_mod_cast Real.log_natCast_nonneg n)
    (by unfold mangoldtSequence complexSequence; exact_mod_cast (vonMangoldt_nonneg (n := n)))

theorem zeta_susceptibility_nonneg (β : ℝ) (hβ : 1 < β) :
    0 ≤ zetaSusceptibility β := by
  unfold zetaSusceptibility LSeries
  rw [Complex.re_tsum (zeta_susceptibility_summable β hβ)]
  exact tsum_nonneg fun n => (Complex.nonneg_iff.mp
    (LSeries.term_nonneg (logmangoldt_nonnegative n) β)).1

theorem prime_power_susceptibility_atom (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    logMul mangoldtSequence (p^m) = ((m : ℝ) * Real.log (p : ℝ)^2 : ℝ) := by
  unfold logMul mangoldtSequence complexSequence
  rw [← Complex.natCast_log, prime_power_length, vonMangoldt_apply_pow hm]
  rw [vonMangoldt_apply_prime hp]
  push_cast
  ring

theorem zeta_susceptibility_pos (β : ℝ) (hβ : 1 < β) :
    0 < zetaSusceptibility β := by
  have hp : 0 < logMul mangoldtSequence 2 := by
    have hh : logMul mangoldtSequence 2 = ((Real.log (2 : ℝ))^2 : ℝ) := by
      simpa only [pow_one, Nat.cast_one, Nat.cast_ofNat, one_mul] using
        prime_power_susceptibility_atom 2 1 Nat.prime_two (by decide)
    rw [hh]
    exact Complex.zero_lt_real.mpr (sq_pos_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2)))
  have ht : 0 < LSeries (logMul mangoldtSequence) (β : ℂ) := by
    unfold LSeries
    exact (zeta_susceptibility_summable β hβ).tsum_pos
      (fun n => LSeries.term_nonneg (logmangoldt_nonnegative n) β) 2
      (LSeries.term_pos (by decide) hp β)
  exact (Complex.pos_iff.mp ht).1

/-- The complete prime-power oscillator susceptibility at positive temperature. -/
theorem prime_oscillator_susceptibility (p : ℕ) (hp : p.Prime) (β : ℝ) (hβ : 0 < β) :
    HasSum (fun m : ℕ => (m : ℝ)*Real.log (p : ℝ)^2 *
      (Real.exp (-β*Real.log (p : ℝ)))^m)
      (Real.log (p : ℝ)^2 * Real.exp (-β*Real.log (p : ℝ)) /
        (1 - Real.exp (-β*Real.log (p : ℝ)))^2) := by
  let r := Real.exp (-β*Real.log (p : ℝ))
  have hl : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hl
  have hh := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (Real.log (p : ℝ)^2)
  convert hh using 1
  · funext m
    change _ = _ * (_ * r^m)
    dsimp [r]
    ring
  · dsimp [r]
    ring

def twistedMangoldt {N : ℕ} (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  fun n => χ n * mangoldtSequence n

theorem twisted_log_derivative {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 < s.re) :
    LSeries (twistedMangoldt χ) s = -deriv (LSeries (fun n => χ n)) s /
      LSeries (fun n => χ n) s :=
  DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs

theorem twisted_mangoldt_abscissa {N : ℕ} (χ : DirichletCharacter ℂ N) :
    abscissaOfAbsConv (twistedMangoldt χ) ≤ (1 : EReal) := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable'
  intro y hy
  exact DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by simp only [Complex.ofReal_re]; exact_mod_cast hy)

theorem twisted_susceptibility {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ)
    (hs : 1 < s.re) :
    HasDerivAt (fun z => -deriv (LSeries (fun n => χ n)) z / LSeries (fun n => χ n) z)
      (-LSeries (logMul (twistedMangoldt χ)) s) s := by
  have hd : HasDerivAt (LSeries (twistedMangoldt χ)) _ s :=
    LSeries_hasDerivAt (lt_of_le_of_lt (twisted_mangoldt_abscissa χ) (by exact_mod_cast hs))
  apply hd.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (continuous_const : Continuous fun _ : ℂ => (1 : ℝ))
    Complex.continuous_re).mem_nhds hs] with z hz
  exact (twisted_log_derivative χ z hz).symm

end InfoGeometry.Canonical.ArithmeticDirichletSusceptibility
