/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Order
set_option autoImplicit false

/-!
# Factorial moments under independent finite-count loss

Probability-generating polynomials encode finite count laws.  This owner
formalizes the pure-loss substitution `G(z) ↦ G(1 - η + ηz)` and proves the
first two factorial-moment scaling laws directly by polynomial chain rule.
It makes no claim about detector noise, estimation, or a physical graviton
state.
-/

namespace InfoGeometry.Probability.CountingStatistics

noncomputable section

open Polynomial

/-- Probability-generating polynomial after independent loss of each count
with transmissivity `η`. -/
def attenuate (G : Polynomial ℝ) (η : ℝ) : Polynomial ℝ :=
  G.comp (C (1 - η) + C η * X)

/-- The first factorial moment encoded by a probability-generating polynomial. -/
def firstFactorialMoment (G : Polynomial ℝ) : ℝ := G.derivative.eval 1

/-- The second factorial moment encoded by a probability-generating polynomial. -/
def secondFactorialMoment (G : Polynomial ℝ) : ℝ := G.derivative.derivative.eval 1

private lemma lossMap_derivative (η : ℝ) :
    (C (1 - η) + C η * X : Polynomial ℝ).derivative = C η := by
  simp [Polynomial.derivative_add]

/-- Pure independent loss scales the mean count by `η`. -/
theorem firstFactorialMoment_attenuate (G : Polynomial ℝ) (η : ℝ) :
    firstFactorialMoment (attenuate G η) = η * firstFactorialMoment G := by
  change (attenuate G η).derivative.eval 1 = η * G.derivative.eval 1
  unfold attenuate
  rw [Polynomial.derivative_comp, lossMap_derivative]
  simp [Polynomial.eval_mul, Polynomial.eval_comp]

/-- Pure independent loss scales the second factorial moment by `η²`. -/
theorem secondFactorialMoment_attenuate (G : Polynomial ℝ) (η : ℝ) :
    secondFactorialMoment (attenuate G η) = η ^ 2 * secondFactorialMoment G := by
  change (attenuate G η).derivative.derivative.eval 1 =
    η ^ 2 * G.derivative.derivative.eval 1
  unfold attenuate
  rw [Polynomial.derivative_comp, lossMap_derivative,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_comp, lossMap_derivative]
  simp [Polynomial.eval_mul, Polynomial.eval_comp]
  ring

/-- For nonzero transmissivity and nonzero input mean, normalized second
factorial moment is invariant under pure independent loss. -/
theorem normalizedSecondFactorialMoment_attenuate
    (G : Polynomial ℝ) (η : ℝ) (hη : η ≠ 0)
    (hmean : firstFactorialMoment G ≠ 0) :
    secondFactorialMoment (attenuate G η) /
        (firstFactorialMoment (attenuate G η)) ^ 2 =
      secondFactorialMoment G / (firstFactorialMoment G) ^ 2 := by
  rw [firstFactorialMoment_attenuate, secondFactorialMoment_attenuate]
  field_simp [hη, hmean]

/-- Probability-generating polynomial for the output occupation of a number
state with `n` quanta under independent pure loss of transmissivity `η`. -/
def fockLossGeneratingPolynomial (n : ℕ) (η : ℝ) : Polynomial ℝ :=
  (C (1 - η) + C η * X) ^ n

/-- Probability of retaining exactly `k` quanta from an `n`-quantum number
state under the finite binomial-loss channel. -/
def fockLossOutcomeWeight (n k : ℕ) (η : ℝ) : ℝ :=
  (n.choose k : ℝ) * η ^ k * (1 - η) ^ (n - k)

/-- Every finite binomial-loss outcome has nonnegative weight for a physical
transmissivity. -/
theorem fockLossOutcomeWeight_nonneg {n k : ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ fockLossOutcomeWeight n k η := by
  have hone_sub_η_nonneg : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  unfold fockLossOutcomeWeight
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hη k))
    (pow_nonneg hone_sub_η_nonneg (n - k))

/-- The outcomes `0,…,n` of the finite number-resolving pure-loss model sum to
one. -/
theorem fockLossOutcomeWeight_normalized (n : ℕ) (η : ℝ) :
    ∑ k ∈ Finset.range (n + 1), fockLossOutcomeWeight n k η = 1 := by
  simpa [fockLossOutcomeWeight, mul_comm, mul_left_comm, mul_assoc] using
    (add_pow η (1 - η) n).symm

/-- The displayed Fock loss polynomial is the generating function of its
explicit binomial outcome law. -/
theorem fockLossGeneratingPolynomial_eq_outcomeGeneratingFunction
    (n : ℕ) (η : ℝ) :
    fockLossGeneratingPolynomial n η =
      ∑ k ∈ Finset.range (n + 1),
        C (fockLossOutcomeWeight n k η) * X ^ k := by
  rw [fockLossGeneratingPolynomial, add_comm (C (1 - η)) (C η * X), add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [fockLossOutcomeWeight, ← Polynomial.C_eq_natCast,
    Polynomial.C_pow, map_mul]
  ring_nf

/-- The Fock loss generating polynomial is normalized at one. -/
theorem fockLossGeneratingPolynomial_normalized (n : ℕ) (η : ℝ) :
    (fockLossGeneratingPolynomial n η).eval 1 = 1 := by
  simp [fockLossGeneratingPolynomial]

/-- Mean occupation in the finite Fock loss channel. -/
theorem fockLossGeneratingPolynomial_mean (n : ℕ) (η : ℝ) :
    (fockLossGeneratingPolynomial n η).derivative.eval 1 = (n : ℝ) * η := by
  by_cases hn : n = 0
  · subst n
    simp [fockLossGeneratingPolynomial]
  let p : Polynomial ℝ := C (1 - η) + C η * X
  have hp' : p.derivative = C η := by simp [p]
  rw [fockLossGeneratingPolynomial, Polynomial.derivative_pow, hp']
  simp

/-- Second factorial moment for the finite Fock loss channel. -/
theorem fockLossGeneratingPolynomial_factorial (n : ℕ) (η : ℝ) :
    ((fockLossGeneratingPolynomial n η).derivative.derivative).eval 1 =
      (n : ℝ) * ((n : ℝ) - 1) * η ^ 2 := by
  by_cases hn0 : n = 0
  · subst n
    simp [fockLossGeneratingPolynomial]
  by_cases hn1 : n = 1
  · subst n
    simp [fockLossGeneratingPolynomial]
  have hn2 : 2 ≤ n := by omega
  let p : Polynomial ℝ := C (1 - η) + C η * X
  have hp1 : p.eval 1 = 1 := by simp [p]
  have hp' : p.derivative = C η := by simp [p]
  have hdd : (p ^ n).derivative.derivative =
      C (n : ℝ) * C ((n - 1 : ℕ) : ℝ) * p ^ (n - 2) * C (η ^ 2) := by
    rw [Polynomial.derivative_pow, hp']
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_C, zero_mul, mul_zero, zero_add, add_zero,
      Polynomial.derivative_pow, hp']
    have hexp : n - 1 - 1 = n - 2 := by omega
    rw [hexp]
    have hCη : C η * C η = C (η ^ 2) := by
      rw [← map_mul, pow_two]
    calc
      C (n : ℝ) * (C ((n - 1 : ℕ) : ℝ) * p ^ (n - 2) * C η) * C η =
          C (n : ℝ) * C ((n - 1 : ℕ) : ℝ) * p ^ (n - 2) * (C η * C η) := by
            ring
      _ = C (n : ℝ) * C ((n - 1 : ℕ) : ℝ) * p ^ (n - 2) * C (η ^ 2) := by rw [hCη]
  rw [fockLossGeneratingPolynomial, hdd]
  simp [p, Nat.cast_sub (by omega : 1 ≤ n)]

/-- For positive transmissivity and nonzero number input, the normalized
second factorial moment is invariant under finite pure loss. -/
theorem fockLoss_g2_invariant {n : ℕ} {η : ℝ}
    (hn : 1 ≤ n) (hη : 0 < η) :
    ((fockLossGeneratingPolynomial n η).derivative.derivative.eval 1) /
        ((fockLossGeneratingPolynomial n η).derivative.eval 1) ^ 2 =
      ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 2 := by
  rw [fockLossGeneratingPolynomial_factorial, fockLossGeneratingPolynomial_mean]
  have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn0)
  field_simp [hnpos, ne_of_gt hη]

/-- A finite classical intensity ensemble with positive mean has normalized
intensity second moment at least one. -/
theorem classical_g2_ge_one {ι : Type*} [Fintype ι]
    (p I : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hmean : 0 < ∑ i, p i * I i) :
    1 ≤ (∑ i, p i * I i ^ 2) / (∑ i, p i * I i) ^ 2 := by
  let μ : ℝ := ∑ i, p i * I i
  have hvar : 0 ≤ ∑ i, p i * (I i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hexp : ∑ i, p i * (I i - μ) ^ 2 = (∑ i, p i * I i ^ 2) - μ ^ 2 := by
    simp_rw [show ∀ i, p i * (I i - μ) ^ 2 =
      p i * I i ^ 2 - 2 * μ * (p i * I i) + μ ^ 2 * p i from fun i => by ring]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
    dsimp [μ]
    ring
  rw [hexp] at hvar
  change 1 ≤ (∑ i, p i * I i ^ 2) / (∑ i, p i * I i) ^ 2
  rw [le_div_iff₀ (sq_pos_of_pos hmean)]
  linarith

/-- A positive occupation Fock number has sub-Poissonian normalized second
factorial moment `(n - 1) / n`. -/
theorem fock_g2_lt_one {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 2 = 1 - 1 / (n : ℝ) ∧
    ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 2 < 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have heq : ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ 2 =
      1 - 1 / (n : ℝ) := by
    field_simp [ne_of_gt hnpos]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnpos
  linarith

/-- In the stated coherent-signal plus thermal-noise moment model, every
strictly positive signal and thermal occupancy raises normalized `g²` above
one. This is a moment identity, not a model of a thermal field state. -/
theorem thermal_noise_breaks_g2_invariance {N_g N_th : ℝ}
    (hNg : 0 < N_g) (hNth : 0 < N_th) :
    let g2 := (N_g ^ 2 + 4 * N_g * N_th + 2 * N_th ^ 2) /
      (N_g + N_th) ^ 2
    g2 = 1 + (2 * N_g * N_th + N_th ^ 2) / (N_g + N_th) ^ 2 ∧
      1 < g2 := by
  intro g2
  have hsum : 0 < N_g + N_th := add_pos hNg hNth
  have hden : 0 < (N_g + N_th) ^ 2 := sq_pos_of_pos hsum
  have heq : g2 = 1 + (2 * N_g * N_th + N_th ^ 2) / (N_g + N_th) ^ 2 := by
    dsimp [g2]
    field_simp [ne_of_gt hden]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnum : 0 < 2 * N_g * N_th + N_th ^ 2 := by positivity
  linarith [div_pos hnum hden]

/-- A finite count law with mass `1/2` at zero and `1/2` at two. -/
def countLawA : Polynomial ℝ := C (1 / 2) + C (1 / 2) * X ^ 2

/-- A distinct finite count law with masses `1/3`, `1/2`, and `1/6` at
occupations zero, one, and three. -/
def countLawB : Polynomial ℝ := C (1 / 3) + C (1 / 2) * X + C (1 / 6) * X ^ 3

/-- The two explicit laws have the same normalization, mean, and second
factorial moment, while their third factorial moments differ. Thus `g²` and
the mean do not identify a finite count distribution. -/
theorem secondCorrelation_does_not_identify_countLaw :
    countLawA.eval 1 = 1 ∧ countLawB.eval 1 = 1 ∧
    firstFactorialMoment countLawA = firstFactorialMoment countLawB ∧
    secondFactorialMoment countLawA = secondFactorialMoment countLawB ∧
    (countLawA.derivative.derivative.derivative).eval 1 ≠
      (countLawB.derivative.derivative.derivative).eval 1 ∧ countLawA ≠ countLawB := by
  refine ⟨by norm_num [countLawA], by norm_num [countLawB],
    by norm_num [countLawA, countLawB, firstFactorialMoment],
    by norm_num [countLawA, countLawB, secondFactorialMoment],
    by norm_num [countLawA, countLawB], ?_⟩
  intro h
  have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
  norm_num [countLawA, countLawB] at hcoeff

end

end InfoGeometry.Probability.CountingStatistics
