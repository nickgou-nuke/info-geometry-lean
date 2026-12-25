/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeDrumScatteringAndConvexGenerator
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Field.GeomSum

noncomputable section
namespace InfoGeometry.Canonical.PrimeEchoVonMangoldt

open PrimeDrumScatteringAndConvexGenerator
open scoped BigOperators ArithmeticFunction

def eulerFactor (p : ℕ) (s : ℂ) : ℂ :=
  (1-primeRoundTripAmp p s)⁻¹

def echoPartial (p : ℕ) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ m ∈ Finset.range N, primeRoundTripAmp p s ^ m

def echoRemainder (p : ℕ) (s : ℂ) (N : ℕ) : ℂ :=
  primeRoundTripAmp p s ^ N * eulerFactor p s

theorem amplitude_ne_one {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    primeRoundTripAmp p s ≠ 1 := by
  intro h
  have hh := primeRoundTripAmp_norm_lt_one hp hs
  rw [h, norm_one] at hh
  exact (lt_irrefl _ hh)

theorem echo_exact_remainder {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    echoPartial p s N + echoRemainder p s N = eulerFactor p s := by
  have h := amplitude_ne_one hp hs
  have hn : 1-primeRoundTripAmp p s ≠ 0 := sub_ne_zero.mpr h.symm
  unfold echoPartial echoRemainder eulerFactor
  have hg := geom_sum_mul_neg (primeRoundTripAmp p s) N
  apply (mul_right_cancel₀ hn)
  rw [add_mul, hg]
  field_simp [hn]
  ring

theorem echo_remainder_norm {p : ℕ} (s : ℂ) (N : ℕ) :
    ‖echoRemainder p s N‖ = ‖primeRoundTripAmp p s‖^N * ‖eulerFactor p s‖ := by
  simp [echoRemainder, norm_pow]

theorem echo_remainder_tendsto_zero {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    Filter.Tendsto (echoRemainder p s) Filter.atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (primeRoundTripAmp_norm_lt_one hp hs)
  change Filter.Tendsto (fun n : ℕ => primeRoundTripAmp p s ^ n * eulerFactor p s) Filter.atTop (nhds 0)
  simpa only [zero_mul] using h.mul_const (eulerFactor p s)

theorem echo_tsum {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    (∑' m : ℕ, primeRoundTripAmp p s ^ m) = eulerFactor p s :=
  (eulerFactor_fabryPerot_echo_hasSum hp hs).tsum_eq

/-- Prime-power echo with the actual mathlib von Mangoldt function. -/
def mangoldtEcho (p : ℕ) (s : ℂ) (m : ℕ) : ℂ :=
  ((Λ (p^(m+1)) : ℝ) : ℂ) * primeRoundTripAmp p s ^ (m+1)

theorem mangoldt_prime_power (p m : ℕ) (hp : p.Prime) :
    Λ (p^(m+1)) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero m),
    ArithmeticFunction.vonMangoldt_apply_prime hp]

theorem mangoldt_echo_eq (p : ℕ) (hp : p.Prime) (s : ℂ) (m : ℕ) :
    mangoldtEcho p s m =
      (Real.log (p : ℝ) : ℂ) *
        Complex.exp (-(((m+1:ℕ):ℂ)*(Real.log (p:ℝ):ℂ)*s)) := by
  unfold mangoldtEcho primeRoundTripAmp
  rw [mangoldt_prime_power p m hp, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem mangoldt_echo_hasSum {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    HasSum (mangoldtEcho p s)
      (((Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s)/(1-primeRoundTripAmp p s)) :=
  (primeDrum_vonMangoldt_echo_hasSum hp.two_le hs).congr_fun
    (fun m => mangoldt_echo_eq p hp s m)

theorem mangoldt_echo_tsum {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    (∑' m, mangoldtEcho p s m) =
      ((Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s)/(1-primeRoundTripAmp p s) :=
  (mangoldt_echo_hasSum hp hs).tsum_eq

theorem mangoldt_echo_finite_remainder {p : ℕ} (hp : p.Prime) {s : ℂ}
    (hs : 0 < s.re) (N : ℕ) :
    (∑ m ∈ Finset.range N, mangoldtEcho p s m) +
      (Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s*echoRemainder p s N =
      ((Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s)/(1-primeRoundTripAmp p s) := by
  have he := congrArg (fun z : ℂ => (Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s*z)
    (echo_exact_remainder hp.two_le hs N)
  simp only [mul_add, echoPartial, Finset.mul_sum, eulerFactor, ← div_eq_mul_inv] at he
  rw [← he]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  rw [mangoldtEcho, mangoldt_prime_power p m hp, pow_succ']
  ring

theorem amplitude_derivative (p : ℕ) (s : ℂ) :
    HasDerivAt (primeRoundTripAmp p)
      (-(Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s) s := by
  unfold primeRoundTripAmp
  convert ((hasDerivAt_id s).const_mul (-(Real.log (p:ℝ):ℂ))).cexp using 1
  · funext x
    simp [neg_mul]
  · simp [neg_mul, mul_comm]

/-- Branch-free negative logarithmic derivative of the individual Euler
factor equals the actual von Mangoldt prime-power echo sum. -/
theorem euler_negative_log_derivative {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    -deriv (eulerFactor p) s / eulerFactor p s = ∑' m, mangoldtEcho p s m := by
  have h := amplitude_ne_one hp.two_le hs
  have hn : 1-primeRoundTripAmp p s ≠ 0 := sub_ne_zero.mpr h.symm
  have hd : HasDerivAt (eulerFactor p)
      (-( (Real.log (p:ℝ):ℂ)*primeRoundTripAmp p s) /
        (1-primeRoundTripAmp p s)^2) s := by
    have hh := ((hasDerivAt_const s (1:ℂ)).sub (amplitude_derivative p s)).inv hn
    convert hh using 1
    · rfl
    · simp
  rw [hd.deriv, mangoldt_echo_tsum hp hs]
  unfold eulerFactor
  field_simp [hn]

end InfoGeometry.Canonical.PrimeEchoVonMangoldt
