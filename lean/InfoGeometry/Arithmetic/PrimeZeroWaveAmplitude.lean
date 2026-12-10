/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import InfoGeometry.Arithmetic.ExplicitFormula
import InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences
import InfoGeometry.Arithmetic.RiemannZetaConjugation

set_option autoImplicit false

/-!
# Amplitude of a zeta-zero power term

For a positive real argument, the modulus of `x ^ ρ` depends only on the real
part of `ρ`. This is the exact analytic statement behind the amplitude
heuristic in the prime-wave discussion. It does not assert an explicit formula
for prime counting or prove the Riemann hypothesis.
-/

namespace InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude

/-- The actual nontrivial zeta zeros of height at most `T` form a finite set,
by the repository's critical-strip compactness theorem. -/
theorem nontrivialZetaZeros_bounded_height_finite (T : ℝ) :
    {ρ : ℂ | InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
      |ρ.im| ≤ T}.Finite := by
  exact InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.criticalStrip_box_zeros_finite T

/-- A canonical finite `Finset` representation of all actual nontrivial zeta
zeros up to height `T`. The defining predicate includes both the zero equation
and exclusion of trivial zeros and `s = 1`. -/
theorem exists_finite_nontrivial_zeta_zeros_bounded_height (T : ℝ) :
    ∃ Z : Finset ℂ, ∀ ρ : ℂ,
      ρ ∈ Z ↔
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T := by
  classical
  let S : Set ℂ := {ρ : ℂ |
    InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
      |ρ.im| ≤ T}
  have hS : S.Finite := nontrivialZetaZeros_bounded_height_finite T
  refine ⟨hS.toFinset, ?_⟩
  intro ρ
  rw [hS.mem_toFinset]
  rfl

/-- Schwarz reflection preserves the repository's nontrivial-zero predicate. -/
theorem nontrivialZetaZero_star {ρ : ℂ}
    (hρ : InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ) :
    InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero
      (star ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [InfoGeometry.Arithmetic.RiemannZetaConjugation.riemannZeta_conj, hρ.1]
    simp
  · rintro ⟨n, hn⟩
    apply hρ.2.1
    have h := congrArg star hn
    exact ⟨n, by simpa using h⟩
  · intro h
    apply hρ.2.2
    have hh := congrArg star h
    simpa using hh

/-- The project finite cutoff sum uses `Icc 1 ⌊x⌋₊`, while Mathlib's
Chebyshev `ψ` uses `Ioc 0 ⌊x⌋₊`. These are the same sum because the von
Mangoldt term at zero vanishes. -/
theorem chebyshevPsi_eq_mathlib (x : ℝ) :
    InfoGeometry.Arithmetic.ExplicitFormula.chebyshevPsi x = Chebyshev.psi x := by
  rw [InfoGeometry.Arithmetic.ExplicitFormula.chebyshevPsi, Chebyshev.psi,
    ← Finset.Icc_add_one_left_eq_Ioc (0 : ℕ)]
  simp

/-- Away from its integer discontinuities, the project's smoothed Chebyshev
carrier is exactly Mathlib's actual Chebyshev `ψ` function. -/
theorem smoothedChebyshevPsi_eq_mathlib {x : ℝ}
    (hx : x ≠ (⌊x⌋₊ : ℝ)) :
    InfoGeometry.Arithmetic.ExplicitFormula.smoothedChebyshevPsi x =
      Chebyshev.psi x := by
  simp [InfoGeometry.Arithmetic.ExplicitFormula.smoothedChebyshevPsi, hx,
    chebyshevPsi_eq_mathlib]

/-- At an integer `n > 0`, the Chebyshev step has size `Λ(n)`, so the
project's endpoint average is exactly `ψ(n) - Λ(n)/2`. This pins down the
discontinuity convention in the finite explicit-formula carrier. -/
theorem smoothedChebyshevPsi_nat_eq (n : ℕ) (hn : 0 < n) :
    InfoGeometry.Arithmetic.ExplicitFormula.smoothedChebyshevPsi (n : ℝ) =
      Chebyshev.psi (n : ℝ) - ArithmeticFunction.vonMangoldt n / 2 := by
  have hstep : Chebyshev.psi (n : ℝ) =
      Chebyshev.psi ((n - 1 : ℕ) : ℝ) + ArithmeticFunction.vonMangoldt n := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
    have hn' : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn.ne')
    simp only [Nat.floor_natCast]
    change (∑ i ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt i) =
      (∑ i ∈ Finset.Icc 0 (n - 1), ArithmeticFunction.vonMangoldt i) +
        ArithmeticFunction.vonMangoldt n
    calc
      (∑ i ∈ Finset.Icc 0 n, ArithmeticFunction.vonMangoldt i) =
          ∑ i ∈ Finset.Icc 0 (n - 1 + 1), ArithmeticFunction.vonMangoldt i := by
            rw [hn']
      _ = (∑ i ∈ Finset.Icc 0 (n - 1), ArithmeticFunction.vonMangoldt i) +
          ArithmeticFunction.vonMangoldt (n - 1 + 1) :=
            Finset.sum_Icc_succ_top (by omega) _
      _ = (∑ i ∈ Finset.Icc 0 (n - 1), ArithmeticFunction.vonMangoldt i) +
          ArithmeticFunction.vonMangoldt n := by rw [hn']
  rw [InfoGeometry.Arithmetic.ExplicitFormula.smoothedChebyshevPsi]
  have hfloor : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [hfloor]
  simp only [↓reduceIte]
  rw [chebyshevPsi_eq_mathlib, chebyshevPsi_eq_mathlib]
  rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]
    norm_num]
  rw [hstep]
  ring

/-- The absolute amplitude of the complex power `x ^ ρ` for positive `x`. -/
theorem complex_power_amplitude (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
    ‖(x : ℂ) ^ ρ‖ = x ^ ρ.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx ρ

/-- The amplitude of the exact `x ^ ρ / ρ` summand used by the finite
explicit-formula carrier. The denominator contributes the fixed factor
`1 / ‖ρ‖`; the growth in `x` is still controlled by `ρ.re`. -/
theorem zeroSum_summand_amplitude (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
    ‖(x : ℂ) ^ ρ / ρ‖ = x ^ ρ.re / ‖ρ‖ := by
  rw [norm_div, complex_power_amplitude x hx ρ]

/-- A zero summand and its conjugate combine into twice the real part of that
summand. This is the finite pair cancellation underlying real-valued zero
packets; it makes no convergence claim. -/
theorem conjugate_zero_summand_pair (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
    (x : ℂ) ^ ρ / ρ + (x : ℂ) ^ star ρ / star ρ =
      ((2 * ((x : ℂ) ^ ρ / ρ).re : ℝ) : ℂ) := by
  have hxarg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact (ne_of_gt Real.pi_pos).symm
  have hpow := Complex.cpow_conj (x : ℂ) ρ hxarg
  have hnum : star ((x : ℂ) ^ ρ) = (x : ℂ) ^ star ρ := by
    simpa using hpow.symm
  have hterm : star ((x : ℂ) ^ ρ / ρ) = (x : ℂ) ^ star ρ / star ρ := by
    rw [star_div₀, hnum]
  rw [← hterm]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.star_def,
      Complex.conj_re]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.star_def,
      Complex.conj_im]
    ring

/-- Separate the growth and oscillation of `x ^ ρ`: the real part controls
the amplitude while the imaginary part appears as logarithmic phase. -/
theorem complex_power_phase_factorization (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
    (x : ℂ) ^ ρ =
      (x ^ ρ.re : ℝ) * Complex.exp (Complex.I * (ρ.im * Real.log x)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, ← Complex.re_add_im ρ, mul_add, Complex.exp_add]
  have hreal :
      Complex.exp ((Real.log x : ℂ) * (ρ.re : ℂ)) = (x ^ ρ.re : ℝ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hx]
  have hphase :
      Complex.exp ((Real.log x : ℂ) * ((ρ.im : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * (ρ.im * Real.log x)) := by
    congr 1
    ring
  rw [hreal, hphase]
  simp

/-- The real part of an individual `x^ρ / ρ` term is its explicit cosine and
sine wave, with frequency `ρ.im` in logarithmic scale. -/
theorem zero_wave_real_part (x : ℝ) (hx : 0 < x) (ρ : ℂ) :
    ((x : ℂ) ^ ρ / ρ).re =
      x ^ ρ.re *
        ((ρ.re * Real.cos (ρ.im * Real.log x) +
          ρ.im * Real.sin (ρ.im * Real.log x)) /
          (ρ.re * ρ.re + ρ.im * ρ.im)) := by
  let θ := ρ.im * Real.log x
  have harg : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := by ring
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [harg, Complex.exp_ofReal_mul_I]
  have hexp' : Complex.exp (Complex.I *
      ((ρ.im * Real.log x : ℝ) : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    simpa [θ] using hexp
  have harg' : Complex.I * ((ρ.im : ℂ) * (Real.log x : ℂ)) =
      Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
  have hfactor : (x : ℂ) ^ ρ =
      (x ^ ρ.re : ℝ) *
        ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) := by
    rw [complex_power_phase_factorization x hx ρ]
    rw [harg', hexp']
  have hreal : ((x : ℂ) ^ ρ).re = x ^ ρ.re * Real.cos θ := by
    rw [hfactor, Complex.mul_re]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_ofReal_re]
  have himag : ((x : ℂ) ^ ρ).im = x ^ ρ.re * Real.sin θ := by
    rw [hfactor, Complex.mul_im]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, Complex.sin_ofReal_re]
  rw [Complex.div_re, hreal, himag, Complex.normSq_apply]
  dsimp [θ]
  ring

/-- Under the critical-line hypothesis, a conjugate pair contributes the
explicit real wave with square-root envelope. The line hypothesis is explicit;
this theorem does not prove RH or assert that such a zero exists. -/
theorem critical_line_conjugate_pair_wave (x : ℝ) (hx : 0 < x) (ρ : ℂ)
    (hline : ρ.re = 1 / 2) :
    (x : ℂ) ^ ρ / ρ + (x : ℂ) ^ star ρ / star ρ =
      ((2 * x ^ (1 / 2 : ℝ) *
        ((1 / 2 * Real.cos (ρ.im * Real.log x) +
          ρ.im * Real.sin (ρ.im * Real.log x)) /
          (1 / 4 + ρ.im * ρ.im)) : ℝ) : ℂ) := by
  rw [conjugate_zero_summand_pair x hx ρ, zero_wave_real_part x hx ρ, hline]
  congr 1
  norm_num [pow_two]
  ring

/-- Conditional RH specialization of the critical-line pair formula to an
actual nontrivial zero of `riemannZeta`. -/
theorem riemannHypothesis_actual_zero_pair_wave (hRH : RiemannHypothesis)
    (x : ℝ) (hx : 0 < x) (ρ : ℂ) (hzero : riemannZeta ρ = 0)
    (hntrivial : ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) (hne_one : ρ ≠ 1) :
    (x : ℂ) ^ ρ / ρ + (x : ℂ) ^ star ρ / star ρ =
      ((2 * x ^ (1 / 2 : ℝ) *
        ((1 / 2 * Real.cos (ρ.im * Real.log x) +
          ρ.im * Real.sin (ρ.im * Real.log x)) /
          (1 / 4 + ρ.im * ρ.im)) : ℝ) : ℂ) := by
  exact critical_line_conjugate_pair_wave x hx ρ
    (hRH ρ hzero hntrivial hne_one)

/-- In logarithmic scale `t = log x`, the oscillatory factor associated with
imaginary part `γ ≠ 0` has signed period `2π/γ`. This is a phase-period law;
it makes no claim about the full prime-counting error or interference among
different zeros. -/
theorem zero_wave_log_phase_period (γ t : ℝ) (hγ : γ ≠ 0) :
    Complex.exp (Complex.I * (γ * (t + 2 * Real.pi / γ))) =
      Complex.exp (Complex.I * (γ * t)) := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
  have harg :
      Complex.I * ((γ : ℂ) * ((t : ℂ) + (2 * Real.pi : ℂ) / γ)) =
        Complex.I * ((γ : ℂ) * (t : ℂ)) + 2 * Real.pi * Complex.I := by
    field_simp [hγc]
  calc
    _ = Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ)) + 2 * Real.pi * Complex.I) := by
      rw [harg]
    _ = Complex.exp (Complex.I * ((γ : ℂ) * (t : ℂ))) := by
      rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A finite collection of zero-power summands is bounded by the sum of its
individual amplitudes. This applies to the finite `zeroSum` carrier; it makes
no claim about convergence of an infinite zero sum. -/
theorem finite_zeroSum_amplitude_bound (x : ℝ) (hx : 0 < x)
    (zeros : Finset ℂ) :
    ‖zeros.sum (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤
      zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖) := by
  refine (norm_sum_le zeros _).trans ?_
  exact Finset.sum_le_sum fun ρ hρ => by
    rw [zeroSum_summand_amplitude x hx ρ]

/-- The finite sum over all actual nontrivial zeta zeros of height at most `T`
obeys the finite amplitude estimate. This uses the repository's critical
strip zero-counting theorem, but asserts no global asymptotic zero count and no
infinite explicit-formula identity. -/
theorem exists_nontrivial_zeta_zero_height_cutoff_amplitude_bound (x T : ℝ)
    (hx : 0 < x) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
        zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖) := by
  obtain ⟨zeros, hzeros⟩ := exists_finite_nontrivial_zeta_zeros_bounded_height T
  refine ⟨zeros, ?_, finite_zeroSum_amplitude_bound x hx zeros⟩
  intro ρ hρ
  exact hzeros ρ |>.mp hρ

/-- The finite height cutoff is closed under complex conjugation, as required
by the conjugate-pair field of the finite explicit-formula packet. -/
theorem exists_conjugation_closed_nontrivial_zeta_height_cutoff (T : ℝ) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      (∀ ρ ∈ zeros, star ρ ∈ zeros) := by
  obtain ⟨zeros, hzeros⟩ := exists_finite_nontrivial_zeta_zeros_bounded_height T
  refine ⟨zeros, ?_, ?_⟩
  · intro ρ hρ
    exact hzeros ρ |>.mp hρ
  · intro ρ hρ
    apply (hzeros (star ρ)).mpr
    refine ⟨nontrivialZetaZero_star ((hzeros ρ).mp hρ).1, ?_⟩
    simpa [Complex.star_def, abs_neg] using ((hzeros ρ).mp hρ).2

/-- A finite zero sum over a conjugation-stable set is real for positive real
`x`. Each term is conjugated by `ρ ↦ star ρ`, and the finite set is invariant
under that involution. -/
theorem finite_zero_sum_real_of_conjugation_closed (x : ℝ) (hx : 0 < x)
    (zeros : Finset ℂ) (hclosed : ∀ ρ ∈ zeros, star ρ ∈ zeros) :
    (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).im = 0 := by
  have hxarg : (x : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hx.le]
    exact (ne_of_gt Real.pi_pos).symm
  have hterm (ρ : ℂ) :
      star ((x : ℂ) ^ ρ / ρ) = (x : ℂ) ^ star ρ / star ρ := by
    rw [star_div₀]
    have hpow := Complex.cpow_conj (x : ℂ) ρ hxarg
    have hnum : star ((x : ℂ) ^ ρ) = (x : ℂ) ^ star ρ := by
      simpa using hpow.symm
    rw [hnum]
  have hsum :
      star (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros) =
        InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros := by
    change star (∑ ρ ∈ zeros, (x : ℂ) ^ ρ / ρ) = _
    rw [star_sum]
    apply Finset.sum_bij (fun ρ _ => star ρ)
    · intro ρ hρ
      exact hclosed ρ hρ
    · intro ρ hρ σ hσ heq
      exact star_injective heq
    · intro ρ hρ
      refine ⟨star ρ, hclosed ρ hρ, ?_⟩
      simp
    · intro ρ hρ
      exact hterm ρ
  have him := congrArg Complex.im hsum
  have him' : -(InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).im =
      (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).im := by
    simpa using him
  linarith

/-- Unconditionally, the real part of any finite zero-power sum is the sum
of its individual cosine/sine waves, retaining each zero's real part as its
own amplitude exponent. No RH premise or convergence of an infinite sum is
involved. -/
theorem finite_zero_sum_real_wave_expansion (x : ℝ) (hx : 0 < x)
    (zeros : Finset ℂ) :
    (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
      Finset.sum zeros (fun (ρ : ℂ) =>
        x ^ ρ.re *
          ((ρ.re * Real.cos (ρ.im * Real.log x) +
            ρ.im * Real.sin (ρ.im * Real.log x)) /
            (ρ.re * ρ.re + ρ.im * ρ.im))) := by
  rw [InfoGeometry.Arithmetic.ExplicitFormula.zeroSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  exact zero_wave_real_part x hx ρ

/-- The canonical bounded-height set of actual nontrivial zeta zeros has the
unconditional finite cosine/sine expansion. The set and height bound are
provided by critical-strip compactness; no RH or infinite explicit formula is
used. -/
theorem exists_actual_zeta_zero_height_cutoff_wave_expansion
    (x T : ℝ) (hx : 0 < x) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
        Finset.sum zeros (fun (ρ : ℂ) =>
          x ^ ρ.re *
            ((ρ.re * Real.cos (ρ.im * Real.log x) +
              ρ.im * Real.sin (ρ.im * Real.log x)) /
              (ρ.re * ρ.re + ρ.im * ρ.im))) := by
  obtain ⟨zeros, hzeros⟩ :=
    exists_finite_nontrivial_zeta_zeros_bounded_height T
  exact ⟨zeros, fun ρ hρ => (hzeros ρ).mp hρ,
    finite_zero_sum_real_wave_expansion x hx zeros⟩

/-- Under RH, a finite set of actual nontrivial zeta zeros has an exact
real-part cosine/sine expansion. Conjugation closure is not needed for this
real-part identity; this is not an infinite explicit formula. -/
theorem finite_RH_zero_sum_real_wave_expansion (hRH : RiemannHypothesis)
    (x : ℝ) (hx : 0 < x) (zeros : Finset ℂ)
    (hzeros : ∀ ρ ∈ zeros,
      InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ) :
    (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
      Finset.sum zeros (fun (ρ : ℂ) =>
        x ^ (1 / 2 : ℝ) *
          ((1 / 2 * Real.cos (ρ.im * Real.log x) +
            ρ.im * Real.sin (ρ.im * Real.log x)) /
            (1 / 4 + ρ.im * ρ.im))) := by
  rw [InfoGeometry.Arithmetic.ExplicitFormula.zeroSum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [zero_wave_real_part x hx ρ]
  have hline := hRH ρ (hzeros ρ hρ).1 (hzeros ρ hρ).2.1 (hzeros ρ hρ).2.2
  rw [hline]
  norm_num [pow_two]

/-- The repository's canonical finite height cutoff of actual nontrivial
zeta zeros has the RH cosine/sine real-part expansion. The cutoff and its
height bound come from the existing zero-finiteness theorem; the conclusion
remains conditional on RH and finite. -/
theorem exists_RH_actual_zero_height_cutoff_wave_expansion
    (hRH : RiemannHypothesis) (x T : ℝ) (hx : 0 < x) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
        Finset.sum zeros (fun (ρ : ℂ) =>
          x ^ (1 / 2 : ℝ) *
            ((1 / 2 * Real.cos (ρ.im * Real.log x) +
              ρ.im * Real.sin (ρ.im * Real.log x)) /
              (1 / 4 + ρ.im * ρ.im))) := by
  obtain ⟨zeros, hzeros, _hclosed⟩ :=
    exists_conjugation_closed_nontrivial_zeta_height_cutoff T
  refine ⟨zeros, hzeros, ?_⟩
  apply finite_RH_zero_sum_real_wave_expansion hRH x hx zeros
  intro ρ hρ
  exact (hzeros ρ hρ).1

/-- Joint finite packet: for one and the same canonical cutoff of actual
nontrivial zeta zeros, RH supplies the square-root cosine/sine real part and
Schwarz reflection makes the complex zero sum real. This is a finite packet,
not an infinite explicit formula. -/
theorem exists_RH_actual_zero_height_cutoff_real_wave_packet
    (hRH : RiemannHypothesis) (x T : ℝ) (hx : 0 < x) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
        Finset.sum zeros (fun (ρ : ℂ) =>
          x ^ (1 / 2 : ℝ) *
            ((1 / 2 * Real.cos (ρ.im * Real.log x) +
              ρ.im * Real.sin (ρ.im * Real.log x)) /
              (1 / 4 + ρ.im * ρ.im))) ∧
      (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).im = 0 := by
  obtain ⟨zeros, hzeros, hclosed⟩ :=
    exists_conjugation_closed_nontrivial_zeta_height_cutoff T
  refine ⟨zeros, hzeros, ?_, ?_⟩
  · apply finite_RH_zero_sum_real_wave_expansion hRH x hx zeros
    intro ρ hρ
    exact (hzeros ρ hρ).1
  · exact finite_zero_sum_real_of_conjugation_closed x hx zeros hclosed

/-- The finite height cutoff of actual nontrivial zeta zeros has a real zero
sum for positive real `x`, by Schwarz reflection and finite height compactness.
-/
theorem exists_actual_zeta_zero_height_cutoff_real_sum (x T : ℝ) (hx : 0 < x) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).im = 0 := by
  obtain ⟨zeros, hzeros, hclosed⟩ :=
    exists_conjugation_closed_nontrivial_zeta_height_cutoff T
  exact ⟨zeros, hzeros, finite_zero_sum_real_of_conjugation_closed x hx zeros hclosed⟩

/-- A finite zero sum is bounded by the envelope associated with any supplied
upper bound `σ` on the real parts. For `x > 1`, each term grows no faster
than `x ^ σ`; the reciprocal norm weights are retained. -/
theorem finite_zeroSum_realpart_bound (x σ : ℝ) (hx : 1 < x)
    (zeros : Finset ℂ) (hreal : ∀ ρ ∈ zeros, ρ.re ≤ σ) :
    ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
      zeros.sum (fun ρ => x ^ σ / ‖ρ‖) := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  calc
    _ ≤ zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖) := by
      simpa [InfoGeometry.Arithmetic.ExplicitFormula.zeroSum] using
        finite_zeroSum_amplitude_bound x hxpos zeros
    _ ≤ zeros.sum (fun ρ => x ^ σ / ‖ρ‖) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      apply div_le_div_of_nonneg_right _ (norm_nonneg ρ)
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hx) (hreal ρ hρ)

/-- Combined finite count-over-height envelope under a general real-part
ceiling `σ`. This separates the growth exponent from the height decay and
requires only pointwise bounds on the supplied finite zero list. -/
theorem finite_zeroSum_realpart_height_bound (x σ H : ℝ)
    (hx : 1 < x) (hH : 0 < H) (zeros : Finset ℂ)
    (hreal : ∀ ρ ∈ zeros, ρ.re ≤ σ)
    (hheight : ∀ ρ ∈ zeros, H ≤ |ρ.im|) :
    ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
      (zeros.card : ℝ) * (x ^ σ) / H := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  calc
    _ ≤ zeros.sum (fun ρ => x ^ σ / ‖ρ‖) :=
      finite_zeroSum_realpart_bound x σ hx zeros hreal
    _ ≤ zeros.sum (fun _ : ℂ => x ^ σ / H) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hden : H ≤ ‖ρ‖ := (hheight ρ hρ).trans (Complex.abs_im_le_norm ρ)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) hH hden
    _ = (zeros.card : ℝ) * (x ^ σ) / H := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- A finite RH zero sum admits a simple count-over-height bound when every
listed zero has imaginary part of absolute value at least `H`. This keeps the
finite cutoff explicit; it does not assert a global zero-counting estimate or
an infinite-series bound. -/
theorem finite_zeroSum_RH_height_bound (hRH : RiemannHypothesis)
    (x H : ℝ) (hx : 1 < x) (hH : 0 < H) (zeros : Finset ℂ)
    (hzeros : ∀ ρ ∈ zeros,
      riemannZeta ρ = 0 ∧
        (¬ ∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1)
    (hheight : ∀ ρ ∈ zeros, H ≤ |ρ.im|) :
    ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
      (zeros.card : ℝ) * (x ^ (1 / 2 : ℝ)) / H := by
  have hxpos : 0 < x := lt_trans zero_lt_one hx
  -- Bound the finite zero sum directly, avoiding any explicit-formula premise.
  calc
    _ ≤ zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖) := by
      simpa [InfoGeometry.Arithmetic.ExplicitFormula.zeroSum] using
        finite_zeroSum_amplitude_bound x hxpos zeros
    _ = zeros.sum (fun ρ => x ^ (1 / 2 : ℝ) / ‖ρ‖) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hline : ρ.re = 1 / 2 := hRH ρ (hzeros ρ hρ).1 (hzeros ρ hρ).2.1
        (hzeros ρ hρ).2.2
      rw [hline]
    _ ≤ zeros.sum (fun _ : ℂ => x ^ (1 / 2 : ℝ) / H) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      have hden : H ≤ ‖ρ‖ := (hheight ρ hρ).trans (Complex.abs_im_le_norm ρ)
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _) hH hden
    _ = (zeros.card : ℝ) * (x ^ (1 / 2 : ℝ)) / H := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- RH square-root envelope for the canonical finite height cutoff of actual
nontrivial zeta zeros. The lower-height separation `H` is an explicit premise;
this does not assert that all zeros have height bounded away from zero or that
the finite sums converge as `T` grows. -/
theorem exists_nontrivial_zeta_zero_height_cutoff_RH_bound
    (hRH : RiemannHypothesis) (x T H : ℝ) (hx : 1 < x) (hH : 0 < H)
    (hheight : ∀ ρ : ℂ,
      InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ →
        |ρ.im| ≤ T → H ≤ |ρ.im|) :
    ∃ zeros : Finset ℂ,
      (∀ ρ ∈ zeros,
        InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
          |ρ.im| ≤ T) ∧
      ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
        (zeros.card : ℝ) * (x ^ (1 / 2 : ℝ)) / H := by
  obtain ⟨zeros, hzeros⟩ := exists_finite_nontrivial_zeta_zeros_bounded_height T
  refine ⟨zeros, ?_, ?_⟩
  · intro ρ hρ
    exact hzeros ρ |>.mp hρ
  · apply finite_zeroSum_RH_height_bound hRH x H hx hH zeros
    · intro ρ hρ
      have hzero := (hzeros ρ).mp hρ
      exact ⟨hzero.1.1, hzero.1.2.1, hzero.1.2.2⟩
    · intro ρ hρ
      have hdata := (hzeros ρ).mp hρ
      exact hheight ρ hdata.1 hdata.2

/-- Under the critical-line real-part condition, the zero-power amplitude has
the square-root scale. This is conditional on the supplied real-part equality.
-/
theorem critical_line_amplitude (x : ℝ) (hx : 0 < x) (ρ : ℂ)
    (hρ : ρ.re = 1 / 2) :
    ‖(x : ℂ) ^ ρ‖ = x ^ (1 / 2 : ℝ) := by
  rw [complex_power_amplitude x hx ρ, hρ]

/-- If the real part lies to the right of the critical line, the power term has
strictly larger amplitude than the square-root scale for `x > 1`.
-/
theorem off_line_amplitude_gt_sqrt (x : ℝ) (hx : 1 < x) (ρ : ℂ)
    (hρ : 1 / 2 < ρ.re) :
    x ^ (1 / 2 : ℝ) < ‖(x : ℂ) ^ ρ‖ := by
  rw [complex_power_amplitude x (by linarith) ρ]
  exact Real.rpow_lt_rpow_of_exponent_lt hx hρ

/-- If a supplied exponent lies to the right of the critical line, its
amplitude divided by the square-root scale tends to infinity. This is a
single-term asymptotic statement; it does not assert existence of such a zeta
zero or dominance of a sum with possible cancellation. -/
theorem off_line_amplitude_ratio_tendsto_atTop (ρ : ℂ)
    (hρ : 1 / 2 < ρ.re) :
    Filter.Tendsto
      (fun x : ℝ => ‖(x : ℂ) ^ ρ‖ / x ^ (1 / 2 : ℝ))
      Filter.atTop Filter.atTop := by
  apply (tendsto_rpow_atTop (sub_pos.mpr hρ)).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  rw [complex_power_amplitude x hx ρ, ← Real.rpow_sub hx]

/-- The RH implication for an actual nontrivial zeta zero, stated only as an
amplitude consequence. The RH proposition itself remains a hypothesis.
-/
theorem riemannHypothesis_zero_amplitude (hRH : RiemannHypothesis)
    (x : ℝ) (hx : 0 < x) (ρ : ℂ) (hzero : riemannZeta ρ = 0)
    (hntrivial : ¬ ∃ n : ℕ, ρ = -2 * (n + 1)) (hne_one : ρ ≠ 1) :
    ‖(x : ℂ) ^ ρ‖ = x ^ (1 / 2 : ℝ) := by
  apply critical_line_amplitude x hx ρ
  exact hRH ρ hzero hntrivial hne_one

/-! ## Constructive finite zero-wave scalar potential -/

/-- The finite set of actual nontrivial zeta zeros with imaginary part bounded
by `T`. This is constructed from the repository's compactness theorem, rather
than supplied as a theorem argument. -/
noncomputable def nontrivialZetaZerosHeightCutoff (T : ℝ) : Finset ℂ :=
  by
    classical
    exact (nontrivialZetaZeros_bounded_height_finite T).toFinset

/-- Membership in the constructed height cutoff is exactly the defining zero
and height condition. -/
theorem mem_nontrivialZetaZerosHeightCutoff (T : ℝ) (ρ : ℂ) :
    ρ ∈ nontrivialZetaZerosHeightCutoff T ↔
      InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
        |ρ.im| ≤ T := by
  classical
  change ρ ∈ (nontrivialZetaZeros_bounded_height_finite T).toFinset ↔ _
  rw [(nontrivialZetaZeros_bounded_height_finite T).mem_toFinset]
  rfl

/-- Finite zero-wave potential: the real part of the actual zero sum with the
sign appearing in the finite explicit-formula correction. This definition
does not identify the finite sum with the Chebyshev staircase. -/
noncomputable def finitePrimeWavePotential (T x : ℝ) : ℝ :=
  -(InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x
    (nontrivialZetaZerosHeightCutoff T)).re

/-- Derivative of the finite zero-wave potential. Every denominator is
nonzero by the owned theorem that nontrivial zeta zeros are nonzero. -/
theorem deriv_finitePrimeWavePotential (T x : ℝ) (hx : 0 < x) :
    deriv (finitePrimeWavePotential T) x =
      -(Finset.sum (nontrivialZetaZerosHeightCutoff T)
        (fun ρ => ((x : ℂ) ^ (ρ - 1)).re)) := by
  let Z := nontrivialZetaZerosHeightCutoff T
  have hsum : HasDerivAt
      (fun y : ℝ => Z.sum (fun ρ => (y : ℂ) ^ ρ / ρ))
      (Z.sum (fun ρ => (x : ℂ) ^ (ρ - 1))) x := by
    apply HasDerivAt.fun_sum
    intro ρ hρ
    have hdata := (mem_nontrivialZetaZerosHeightCutoff T ρ).mp (by simpa [Z] using hρ)
    have hρne := InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.nontrivialZero_ne_zero hdata.1
    have hterm := (hasDerivAt_ofReal_cpow_const hx.ne' hρne).div_const ρ
    convert hterm using 1
    field_simp [hρne]
  have hrealPos : HasDerivAt
      (fun y : ℝ => (Z.sum (fun ρ => (y : ℂ) ^ ρ / ρ)).re)
      (Z.sum (fun ρ => (x : ℂ) ^ (ρ - 1))).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hsum
  have hrealNeg : HasDerivAt
      (fun y : ℝ => -(Z.sum (fun ρ => (y : ℂ) ^ ρ / ρ)).re)
      (-((Z.sum (fun ρ => (x : ℂ) ^ (ρ - 1))).re) : ℝ) x := hrealPos.neg
  have hderivNeg : deriv
      (fun y : ℝ => -(Z.sum (fun ρ => (y : ℂ) ^ ρ / ρ)).re) x =
        -((Z.sum (fun ρ => (x : ℂ) ^ (ρ - 1))).re) := by
    exact hrealNeg.deriv
  change deriv (fun y : ℝ => -(Z.sum (fun ρ => (y : ℂ) ^ ρ / ρ)).re) x = _
  rw [hderivNeg]
  simp only [Complex.re_sum]
  simp [Z]

end InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude
