import Mathlib.Data.Nat.Factorization.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.PNat.Basic
import InfoGeometry.Arithmetic.BostConnesSystem
import InfoGeometry.Arithmetic.PrimonGasPartition
import InfoGeometry.Arithmetic.UResRepresentations
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
# Möbius/Weyl sign character, Euler denominator, and `U_res` operator

This file proves that:
* `weylSign` is a multiplicative sign character taking `-1` on primes (`weylSign_mul`, `weylSign_prime`),
* on squarefree integers `weylSign n = (ArithmeticFunction.moebius n : ℂ)` (`weylSign_eq_moebius_of_squarefree`),
* Dirichlet Möbius inversion `(μ * ζ : ArithmeticFunction ℤ) = 1` lifts to `ζ(s) * L(μ, s) = 1` and
  convergence of the infinite Weyl denominator product `∏_p (1 - p⁻ˢ) → ζ(s)⁻¹` for `1 < s.re`, and
* `uResOperator s f n := weylSign n * n^(-s) * f n` gives a concrete `ℕ+ → ℂ` representation whose
  `s = 0` parity operator is an exact involution with prime sign-flips.
-/

open Complex

namespace InfoGeometry.Arithmetic.MoebiusWeylEuler

open BostConnesSystem
open PrimonGasPartition
open UResRepresentations

/- ##The Möbius Function as Weyl Sign -/

/--
A Liouville-style sign readout on positive naturals.  Despite the historical
name, this definition is not a proof of a Weyl-group or Möbius-function
identification.
-/
noncomputable def weylSign (n : ℕ+) : ℂ :=
  (ArithmeticFunction.liouville (n : ℕ) : ℂ)

/-! ## 1. Multiplicative Weyl sign character and Möbius restriction on squarefree indices -/

@[simp] theorem weylSign_one : weylSign 1 = 1 := by
  simp [weylSign, ArithmeticFunction.liouville_apply_one]

theorem weylSign_mul (m n : ℕ+) : weylSign (m * n) = weylSign m * weylSign n := by
  simp only [weylSign, PNat.mul_coe, ArithmeticFunction.liouville_apply_mul, Int.cast_mul]

theorem weylSign_prime (p : ℕ+) (hp : Nat.Prime (p : ℕ)) : weylSign p = -1 := by
  have h1 : ArithmeticFunction.cardFactors (p : ℕ) = 1 :=
    ArithmeticFunction.cardFactors_apply_prime hp
  simp [weylSign, ArithmeticFunction.liouville_apply p.pos.ne', h1]

@[simp] theorem weylSign_sq (n : ℕ+) : weylSign n ^ 2 = 1 := by
  rw [sq, weylSign, ArithmeticFunction.liouville_apply n.pos.ne']
  norm_cast
  rw [← pow_add, ← two_mul, pow_mul]
  simp

theorem weylSign_eq_moebius_of_squarefree (n : ℕ+) (h : IsSquarefree n) :
    weylSign n = (ArithmeticFunction.moebius (n : ℕ) : ℂ) := by
  have hsq : Squarefree (n : ℕ) := (isSquarefree_iff_nat n).mp h
  rw [weylSign, ArithmeticFunction.liouville_apply n.pos.ne',
    ArithmeticFunction.moebius_apply_of_squarefree hsq]

theorem moebius_eq_zero_of_not_squarefree (n : ℕ+) (h : ¬ IsSquarefree n) :
    ArithmeticFunction.moebius (n : ℕ) = 0 := by
  have hnsq : ¬ Squarefree (n : ℕ) := fun hs => h ((isSquarefree_iff_nat n).mpr hs)
  exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq

/-! ## 2. Dirichlet Möbius inversion, zeta inverse, and infinite Weyl denominator formula -/

open scoped LSeries.notation

theorem moebius_dirichlet_inverse :
    (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 :=
  ArithmeticFunction.moebius_mul_coe_zeta

theorem zeta_mul_moebius_LSeries_eq_one {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = 1 :=
  bosonicPrimon_mul_moebius_LSeries hs

/-- Infinite Weyl denominator formula: `∏_{p < n} (1 - p⁻ˢ) → ζ(s)⁻¹` as `n → ∞` for `1 < s.re`. -/
theorem infinite_weyl_denominator_tendsto {s : ℂ} (hs : 1 < s.re) :
    Filter.Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-s)))
      Filter.atTop (nhds (riemannZeta s)⁻¹) := by
  have hinv : Filter.Tendsto
      (fun n : ℕ => (∏ p ∈ Nat.primesBelow n, (1 - (p : ℂ) ^ (-s))⁻¹)⁻¹)
      Filter.atTop (nhds (riemannZeta s)⁻¹) :=
    (riemannZeta_eulerProduct hs).inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
  refine hinv.congr (fun n => ?_)
  rw [Finset.prod_inv_distrib, inv_inv]

/-! ## 3. Concrete `U_res` Weyl-sign parity operator on `ℕ+ → ℂ` -/

/-- Residue-graded Weyl sign operator `(U_res(s) f)(n) = weylSign(n) · n^(-s) · f(n)`. -/
noncomputable def uResOperator (s : ℂ) (f : ℕ+ → ℂ) (n : ℕ+) : ℂ :=
  weylSign n * (n : ℂ) ^ (-s) * f n

theorem uResOperator_add (s : ℂ) (f g : ℕ+ → ℂ) :
    uResOperator s (fun n => f n + g n) =
      fun n => uResOperator s f n + uResOperator s g n := by
  funext n
  simp [uResOperator, mul_add]

theorem uResOperator_smul (s c : ℂ) (f : ℕ+ → ℂ) :
    uResOperator s (fun n => c * f n) = fun n => c * uResOperator s f n := by
  funext n
  simp [uResOperator]
  ring

theorem uResOperator_zero_involution (f : ℕ+ → ℂ) :
    uResOperator 0 (uResOperator 0 f) = f := by
  funext n
  simp only [uResOperator, neg_zero, Complex.cpow_zero, mul_one]
  rw [← mul_assoc, show weylSign n * weylSign n = weylSign n ^ 2 by ring, weylSign_sq, one_mul]

theorem uResOperator_prime_sign_flip (s : ℂ) (f : ℕ+ → ℂ) (p n : ℕ+) (hp : Nat.Prime (p : ℕ)) :
    uResOperator s f (p * n) =
      -(weylSign n * (p : ℂ) ^ (-s) * (n : ℂ) ^ (-s) * f (p * n)) := by
  rw [uResOperator, weylSign_mul, weylSign_prime p hp, PNat.mul_coe, Nat.cast_mul]
  simp_rw [← Complex.ofReal_natCast]
  rw [Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ring

end InfoGeometry.Arithmetic.MoebiusWeylEuler
