/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.FiniteTomitaKuboMori
import InfoGeometry.Canonical.PrimeEchoVonMangoldt

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ArithmeticLogarithmicDerivation
open ArithmeticFunction
open scoped ArithmeticFunction zeta Moebius BigOperators

/-- Dilation on the Dirichlet convolution ring, not pointwise multiplication of
arithmetic functions. -/
def dilation (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => Real.log (n : ℝ) * f n, by simp⟩

@[simp] theorem dilation_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    dilation f n = Real.log (n : ℝ)*f n := rfl

theorem dilation_leibniz (f g : ArithmeticFunction ℝ) :
    dilation (f*g) = dilation f*g+f*dilation g := by
  ext n
  simp only [dilation_apply, ArithmeticFunction.mul_apply, ArithmeticFunction.add_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hh := Nat.mem_divisorsAntidiagonal.mp hij
  have hi : ij.1 ≠ 0 := by
    intro h; exact hh.2 (by simpa [h] using hh.1.symm)
  have hj : ij.2 ≠ 0 := by
    intro h; exact hh.2 (by simpa [h] using hh.1.symm)
  have hlog : Real.log (n : ℝ) = Real.log (ij.1 : ℝ)+Real.log (ij.2 : ℝ) := by
    rw [← hh.1, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hi) (Nat.cast_ne_zero.mpr hj)]
  rw [hlog]
  ring

/-- Commutator of dilation with left convolution multiplication. -/
theorem dilation_commutator (f g : ArithmeticFunction ℝ) :
    dilation (f*g)-f*dilation g = dilation f*g := by
  rw [dilation_leibniz, add_sub_cancel_right]

/-- The arithmetic Maurer–Cartan logarithmic derivative on convolution units. -/
def logDerivative (u : (ArithmeticFunction ℝ)ˣ) : ArithmeticFunction ℝ :=
  (↑u⁻¹ : ArithmeticFunction ℝ) * dilation ↑u

theorem logDerivative_mul (u v : (ArithmeticFunction ℝ)ˣ) :
    logDerivative (u*v) = logDerivative u + logDerivative v := by
  unfold logDerivative
  simp only [mul_inv_rev, Units.val_mul, dilation_leibniz, mul_add]
  calc
    (↑v⁻¹ : ArithmeticFunction ℝ) * ↑u⁻¹ * (dilation ↑u * ↑v) +
        (↑v⁻¹ : ArithmeticFunction ℝ) * ↑u⁻¹ * (↑u * dilation ↑v) =
      ((↑v⁻¹ : ArithmeticFunction ℝ)*↑v)*(↑u⁻¹*dilation ↑u) +
        ((↑u⁻¹ : ArithmeticFunction ℝ)*↑u)*(↑v⁻¹*dilation ↑v) := by ring
    _ = _ := by simp

theorem dilation_zeta : dilation (ζ : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · simp [dilation_apply, zeta_apply_ne hn]

theorem mangoldt_logarithmic_derivative :
    (μ : ArithmeticFunction ℝ)*dilation (ζ : ArithmeticFunction ℝ) = Λ := by
  rw [dilation_zeta, moebius_mul_log_eq_vonMangoldt]

theorem mangoldt_logarithmic_derivative_unique (f : ArithmeticFunction ℝ)
    (h : f*(ζ : ArithmeticFunction ℝ) = dilation (ζ : ArithmeticFunction ℝ)) : f = Λ := by
  rw [← mul_one f, ← coe_zeta_mul_coe_moebius, ← mul_assoc, h, dilation_zeta,
    log_mul_moebius_eq_vonMangoldt]

/-- At each prime power the derivative eigenvalue is the repeated primitive length. -/
theorem prime_power_length (p m : ℕ) :
    Real.log ((p^m : ℕ) : ℝ) = (m : ℝ)*Real.log (p : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]

def dirichletMode (n : ℕ) (s : ℝ) := Real.exp (-s * Real.log (n : ℝ))

theorem dirichlet_mode_derivative (n : ℕ) (s : ℝ) :
    HasDerivAt (dirichletMode n) (-Real.log (n : ℝ)*dirichletMode n s) s := by
  unfold dirichletMode
  convert (((hasDerivAt_id s).neg).mul_const (Real.log (n : ℝ))).exp using 1
  · funext t
    simp [id]
  · simp [id]
    ring

/-- Finite primitive. For x in a bounded interval a large enough cutoff gives
the full locally finite primitive exactly. -/
def mangoldtPrimitive (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, Λ n * max (x-(n : ℝ)) 0

def mangoldtSlope (k : ℕ) : ℝ := ∑ n ∈ Finset.range (k+1), Λ n

theorem mangoldt_slope_jump (k : ℕ) :
    mangoldtSlope (k+1)-mangoldtSlope k = Λ (k+1) := by
  unfold mangoldtSlope
  rw [Finset.sum_range_succ]
  ring

theorem mangoldt_slope_monotone (k : ℕ) : mangoldtSlope k ≤ mangoldtSlope (k+1) := by
  have h := mangoldt_slope_jump k
  linarith [vonMangoldt_nonneg (n := k+1)]

/-- Classical derivative on every open unit interval away from the atomic support. -/
theorem mangoldt_primitive_derivative (N k : ℕ) (hk : k<N) (x : ℝ)
    (hx : (k : ℝ)<x) (hx' : x<(k : ℝ)+1) :
    HasDerivAt (mangoldtPrimitive N) (mangoldtSlope k) x := by
  have hh : HasDerivAt (mangoldtPrimitive N)
      (∑ n ∈ Finset.range N, if n≤k then Λ n else 0) x := by
    unfold mangoldtPrimitive
    apply HasDerivAt.fun_sum
    intro n hn
    by_cases h : n≤k
    · have hnx : (n : ℝ)<x := lt_of_le_of_lt (by exact_mod_cast h) hx
      have hd : HasDerivAt (fun y : ℝ => Λ n * (y-(n : ℝ))) (Λ n) x := by
        simpa using ((hasDerivAt_id x).sub_const (n : ℝ)).const_mul (Λ n)
      rw [if_pos h]
      apply hd.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hnx] with y hy
      have hy' : (n : ℝ)<y := hy
      rw [max_eq_left (sub_nonneg.mpr hy'.le)]
    · have hn' : k+1≤n := by omega
      have hnx : x<(n : ℝ) := lt_of_lt_of_le hx' (by exact_mod_cast hn')
      rw [if_neg h]
      apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds hnx] with y hy
      have hy' : y<(n : ℝ) := hy
      rw [max_eq_right (sub_nonpos.mpr hy'.le), mul_zero]
  convert hh using 1
  unfold mangoldtSlope
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Actual convexity of the finite arithmetic primitive. -/
theorem mangoldt_primitive_convex (N : ℕ) :
    ConvexOn ℝ Set.univ (mangoldtPrimitive N) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, mangoldtPrimitive, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have h : max (a*x+b*y-(n : ℝ)) 0 ≤
      a*max (x-(n : ℝ)) 0+b*max (y-(n : ℝ)) 0 := by
    apply max_le
    · have h1 := mul_le_mul_of_nonneg_left (le_max_left (x-(n : ℝ)) 0) ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (y-(n : ℝ)) 0) hb
      calc
        a*x+b*y-(n : ℝ) = a*(x-(n : ℝ))+b*(y-(n : ℝ)) := by linear_combination (n : ℝ)*hab
        _ ≤ _ := add_le_add h1 h2
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  calc
    Λ n * max (a*x+b*y-(n : ℝ)) 0 ≤ Λ n * (a*max (x-(n : ℝ)) 0+b*max (y-(n : ℝ)) 0) :=
      mul_le_mul_of_nonneg_left h vonMangoldt_nonneg
    _ = _ := by ring

/-- The arithmetic atom is exactly the jump of the actual classical derivative
across a lattice point, independent of the sufficient cutoff. -/
theorem mangoldt_derivative_jump (N k : ℕ) (hk : k+1<N) :
    deriv (mangoldtPrimitive N) ((k+1:ℕ)+ (1/2:ℝ)) -
      deriv (mangoldtPrimitive N) ((k:ℝ)+(1/2:ℝ)) = Λ (k+1) := by
  rw [(mangoldt_primitive_derivative N (k+1) hk _ (by norm_num) (by norm_num)).deriv,
    (mangoldt_primitive_derivative N k (by omega) _ (by linarith) (by linarith)).deriv]
  exact mangoldt_slope_jump k

open FiniteTomitaKuboMori SouriauModularGibbs SouriauFiniteGibbsEquivariance FaithfulModularDrazin

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

def arithmeticEnergy (n : ι → ℕ) (i : ι) : ℝ := Real.log (n i : ℝ)
def arithmeticCost (n : ι → ℕ) (β : ℝ) (i : ι) : ℝ := β*arithmeticEnergy n i

/-- The modular frequency is the difference of arithmetic scaling eigenvalues. -/
theorem arithmetic_modular_gap (n : ι → ℕ) (β : ℝ) (i j : ι) :
    gap (probability (arithmeticCost n β)) (i,j) =
      β*(arithmeticEnergy n j-arithmeticEnergy n i) := by
  have hi := modular_energy_formula (arithmeticCost n β) i
  have hj := modular_energy_formula (arithmeticCost n β) j
  unfold modularEnergy arithmeticCost at hi hj
  unfold gap arithmeticCost
  dsimp
  linarith [hi,hj, mul_sub β (arithmeticEnergy n j) (arithmeticEnergy n i)]

theorem arithmetic_massieu_kubo (n : ι → ℕ) (β : ℝ) :
    deriv (deriv (fun s => Real.log (partition
      (costRay (arithmeticCost n β) (arithmeticEnergy n) s)))) 0 =
      kuboPair (probability (arithmeticCost n β))
        (Matrix.diagonal (centered (arithmeticCost n β) (arithmeticEnergy n)))
        (Matrix.diagonal (centered (arithmeticCost n β) (arithmeticEnergy n))) :=
  kubo_gibbs_massieu_hessian _ _

end InfoGeometry.Canonical.ArithmeticLogarithmicDerivation
