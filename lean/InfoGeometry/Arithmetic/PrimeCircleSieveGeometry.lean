/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeCircleSieve
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circle chains and the zero sets of arithmetic sine waves

The circles are native metric spheres in the complex plane. Their centers lie
on the real axis, so the real axis cuts each circle at the two ends of a
diameter. Adjacent circles meet at one endpoint. The union of these endpoints
at natural-number positions is exactly divisibility.

For positive `d`, the wave `sin (π * x / d)` has the same natural-number zero
set. A shift by `d` reverses its sign; a shift by `2 * d` is a period. No
Euler product or zeta-zero statement is inferred from this zero-set identity.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeCircleSieveGeometry

/-- The `k`th circle in the chain of diameter `d`, as a genuine metric sphere
in the Euclidean complex plane. -/
def circle (d k : ℕ) : Set ℂ :=
  Metric.sphere ((((k : ℝ) + 1 / 2) * (d : ℝ) : ℝ) : ℂ) ((d : ℝ) / 2)

/-- The Cartesian circle equation follows from the native complex metric. -/
theorem mem_circle_iff (d k : ℕ) (z : ℂ) :
    z ∈ circle d k ↔
      (z.re - ((k : ℝ) + 1 / 2) * (d : ℝ)) ^ 2 + z.im ^ 2 =
        ((d : ℝ) / 2) ^ 2 := by
  change dist z ((((k : ℝ) + 1 / 2) * (d : ℝ) : ℝ) : ℂ) = (d : ℝ) / 2 ↔ _
  rw [Complex.dist_eq_re_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)

/-- Each circle meets the real axis at its two diameter endpoints. -/
theorem real_mem_circle_iff (d k : ℕ) (x : ℝ) :
    (x : ℂ) ∈ circle d k ↔
      x = ((k * d : ℕ) : ℝ) ∨ x = (((k + 1) * d : ℕ) : ℝ) := by
  change dist (x : ℂ) ((((k : ℝ) + 1 / 2) * (d : ℝ) : ℝ) : ℂ) =
    (d : ℝ) / 2 ↔ _
  rw [Complex.dist_of_im_eq (by simp)]
  simp only [Complex.ofReal_re, Real.dist_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [abs_eq (by positivity)]
  constructor
  · rintro (h | h)
    · right
      nlinarith only [h]
    · left
      nlinarith only [h]
  · rintro (rfl | rfl)
    · right
      ring
    · left
      ring

/-- Positive-diameter neighboring circles have exactly one common point.
This establishes their mutual tangency, not tangency to the real axis. -/
theorem adjacent_circle_intersection (d k : ℕ) (hd : 0 < d) :
    circle d k ∩ circle d (k + 1) =
      {((((k + 1) * d : ℕ) : ℝ) : ℂ)} := by
  ext z
  constructor
  · intro hz
    have h₀ := (mem_circle_iff d k z).mp hz.1
    have h₁ := (mem_circle_iff d (k + 1) z).mp hz.2
    simp only [Nat.cast_add, Nat.cast_one] at h₁
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    have hfactor :
        (d : ℝ) * (z.re - ((k : ℝ) + 1) * (d : ℝ)) = 0 := by
      nlinarith only [h₀, h₁]
    have hx : z.re = ((k : ℝ) + 1) * (d : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hd')
    have hy2 : z.im ^ 2 = 0 := by
      rw [hx] at h₀
      nlinarith only [h₀]
    have hy : z.im = 0 := sq_eq_zero_iff.mp hy2
    change z = _
    apply Complex.ext <;> simp [hx, hy, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  · intro hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    constructor
    · exact (real_mem_circle_iff d k _).mpr (Or.inr rfl)
    · exact (real_mem_circle_iff d (k + 1) _).mpr (Or.inl rfl)

/-- A chain reaches a natural-number position if one of its circles contains
that point of the real axis. -/
def chainHits (d n : ℕ) : Prop :=
  ∃ k : ℕ, ((n : ℝ) : ℂ) ∈ circle d k

/-- The geometry of the chain gives exactly native natural divisibility. -/
theorem chainHits_iff_dvd (d n : ℕ) : chainHits d n ↔ d ∣ n := by
  constructor
  · rintro ⟨k, hk⟩
    rcases (real_mem_circle_iff d k (n : ℝ)).mp hk with hk | hk
    · have h : n = k * d := by exact_mod_cast hk
      exact ⟨k, by simpa [mul_comm] using h⟩
    · have h : n = (k + 1) * d := by exact_mod_cast hk
      exact ⟨k + 1, by simpa [mul_comm] using h⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, (real_mem_circle_iff d k _).mpr (Or.inl ?_)⟩
    simp [mul_comm]

/-- Geometric incidence is decidable through the proved divisibility criterion. -/
instance instDecidableChainHits (d n : ℕ) : Decidable (chainHits d n) :=
  decidable_of_iff (d ∣ n) (chainHits_iff_dvd d n).symm

/-- The arithmetic collision finset is exactly the set of smaller chains
that reach the point in the native circle geometry. -/
theorem collisionDivisors_eq_chainHits_filter (n : ℕ) :
    PrimeCircleSieve.collisionDivisors n =
      (Finset.Ico 2 n).filter (fun d => chainHits d n) := by
  simpa only [chainHits_iff_dvd] using
    PrimeCircleSieve.collisionDivisors_eq_filter_Ico n

/-- A natural number at least two is prime precisely when no strictly smaller
nontrivial circle chain reaches it. -/
theorem prime_iff_no_smaller_chain {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ ∀ d : ℕ, 2 ≤ d → d < n → ¬chainHits d n := by
  rw [← PrimeCircleSieve.collisionCount_eq_zero_iff_prime hn,
    PrimeCircleSieve.collisionCount, Finset.card_eq_zero,
    collisionDivisors_eq_chainHits_filter, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_Ico, and_imp]

/-- Including the unit chain and the chain of the point itself gives exactly
the native divisor finset. At zero, both finite sets are empty. -/
theorem chainHits_filter_eq_divisors (n : ℕ) :
    (Finset.Icc 1 n).filter (fun d => chainHits d n) = n.divisors := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, chainHits_iff_dvd,
    Nat.divisors, Finset.mem_Ico, Nat.lt_add_one_iff]

/-- The number of distinct chains with steps in `[1,n]` that reach `n`.
This counts chains, not the two individual circles meeting at each endpoint. -/
def chainCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => chainHits d n)).card

/-- The full chain count is literally the native divisor count. -/
theorem chainCount_eq_divisorCount (n : ℕ) : chainCount n = n.divisors.card := by
  exact congrArg Finset.card (chainHits_filter_eq_divisors n)

/-- Removing the unit chain and the self chain leaves the collision count
used by the sieve operator. -/
theorem chainCount_eq_collisionCount_add_two {n : ℕ} (hn : 2 ≤ n) :
    chainCount n = PrimeCircleSieve.collisionCount n + 2 := by
  rw [chainCount_eq_divisorCount]
  exact (PrimeCircleSieve.collisionCount_add_two hn).symm

/-- The natural-number zero set of the arithmetic sine wave is the set of
multiples of `d`. Positivity excludes the identically-zero divided-by-zero
expression at `d = 0`. -/
theorem sine_eq_zero_iff_dvd (d n : ℕ) (hd : 0 < d) :
    Real.sin (Real.pi * (n : ℝ) / (d : ℝ)) = 0 ↔ d ∣ n := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    have heq : (n : ℝ) = (d : ℝ) * (k : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      calc
        Real.pi * (n : ℝ) = ((k : ℝ) * Real.pi) * (d : ℝ) :=
          ((eq_div_iff hd').mp hk).symm
        _ = Real.pi * ((d : ℝ) * (k : ℝ)) := by ring
    have heq' : (n : ℤ) = (d : ℤ) * k := by exact_mod_cast heq
    exact Int.natCast_dvd_natCast.mp ⟨k, heq'⟩
  · rintro ⟨k, rfl⟩
    have harg :
        Real.pi * ((d * k : ℕ) : ℝ) / (d : ℝ) = (k : ℝ) * Real.pi := by
      push_cast
      field_simp [hd']
    rw [harg, Real.sin_nat_mul_pi]

/-- The circle chain and the sine wave have exactly the same natural-number
incidence set. -/
theorem chainHits_iff_sine_eq_zero (d n : ℕ) (hd : 0 < d) :
    chainHits d n ↔ Real.sin (Real.pi * (n : ℝ) / (d : ℝ)) = 0 := by
  rw [chainHits_iff_dvd, sine_eq_zero_iff_dvd d n hd]

/-- A shift by one chain spacing is an antiperiod of the wave. -/
theorem sine_step_antiperiodic (d : ℕ) (hd : 0 < d) (x : ℝ) :
    Real.sin (Real.pi * (x + (d : ℝ)) / (d : ℝ)) =
      -Real.sin (Real.pi * x / (d : ℝ)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have harg : Real.pi * (x + (d : ℝ)) / (d : ℝ) =
      Real.pi * x / (d : ℝ) + Real.pi := by
    field_simp [hd']
  rw [harg, Real.sin_add_pi]

/-- Twice the chain spacing is a period of the wave itself. -/
theorem sine_two_step_periodic (d : ℕ) (hd : 0 < d) (x : ℝ) :
    Real.sin (Real.pi * (x + 2 * (d : ℝ)) / (d : ℝ)) =
      Real.sin (Real.pi * x / (d : ℝ)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have harg : Real.pi * (x + 2 * (d : ℝ)) / (d : ℝ) =
      Real.pi * x / (d : ℝ) + 2 * Real.pi := by
    field_simp [hd']
  rw [harg, Real.sin_add_two_pi]

end InfoGeometry.Arithmetic.PrimeCircleSieveGeometry
