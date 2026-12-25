/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Probability.CountingStatistics

set_option autoImplicit false

/-!
# Independent loss and background in finite counting statistics

The input and background are normalized probability-generating polynomials.
The algebraic identities hold without coefficient positivity. Physical count laws
also require nonnegative coefficients and a transmissivity in `[0, 1]`.
The second factorial cumulant is additive under independent superposition.
-/

namespace InfoGeometry.Probability.LossBackgroundInference

open Polynomial CountingStatistics

noncomputable section

/-- Second factorial cumulant of a normalized generating polynomial. -/
def factorialCumulant₂ (G : Polynomial ℝ) : ℝ :=
  secondFactorialMoment G - (firstFactorialMoment G) ^ 2

theorem firstFactorialMoment_mul (G H : Polynomial ℝ)
    (hG : G.eval 1 = 1) (hH : H.eval 1 = 1) :
    firstFactorialMoment (G * H) =
      firstFactorialMoment G + firstFactorialMoment H := by
  simp [firstFactorialMoment, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul, hG, hH, add_comm]

theorem secondFactorialMoment_mul (G H : Polynomial ℝ)
    (hG : G.eval 1 = 1) (hH : H.eval 1 = 1) :
    secondFactorialMoment (G * H) = secondFactorialMoment G +
      2 * firstFactorialMoment G * firstFactorialMoment H + secondFactorialMoment H := by
  simp only [secondFactorialMoment, firstFactorialMoment,
    Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.eval_add, Polynomial.eval_mul, hG, hH, mul_one]
  ring

theorem attenuate_eval_one (G : Polynomial ℝ) (η : ℝ) :
    (attenuate G η).eval 1 = G.eval 1 := by
  simp [attenuate, Polynomial.eval_comp]

theorem factorialCumulant₂_mul (G H : Polynomial ℝ)
    (hG : G.eval 1 = 1) (hH : H.eval 1 = 1) :
    factorialCumulant₂ (G * H) = factorialCumulant₂ G + factorialCumulant₂ H := by
  rw [factorialCumulant₂, secondFactorialMoment_mul G H hG hH,
    firstFactorialMoment_mul G H hG hH]
  unfold factorialCumulant₂
  ring

theorem factorialCumulant₂_attenuate (G : Polynomial ℝ) (η : ℝ) :
    factorialCumulant₂ (attenuate G η) = η ^ 2 * factorialCumulant₂ G := by
  rw [factorialCumulant₂, secondFactorialMoment_attenuate,
    firstFactorialMoment_attenuate]
  unfold factorialCumulant₂
  ring

/-- Loss followed by independent background adds the background cumulant. -/
theorem factorialCumulant₂_loss_background (G H : Polynomial ℝ) (η : ℝ)
    (hG : G.eval 1 = 1) (hH : H.eval 1 = 1) :
    factorialCumulant₂ (attenuate G η * H) =
      η ^ 2 * factorialCumulant₂ G + factorialCumulant₂ H := by
  rw [factorialCumulant₂_mul _ _ (by rw [attenuate_eval_one, hG]) hH,
    factorialCumulant₂_attenuate]

/-- A negative input factorial cumulant survives pure loss with positive efficiency. -/
theorem subPoissonian_attenuate (G : Polynomial ℝ) {η : ℝ}
    (hη : 0 < η) (hG : factorialCumulant₂ G < 0) :
    factorialCumulant₂ (attenuate G η) < 0 := by
  rw [factorialCumulant₂_attenuate]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hη) hG

/-- With independent Poisson-like background (zero second factorial cumulant),
the sign of the signal cumulant is preserved for nonzero efficiency. -/
theorem subPoissonian_loss_background (G H : Polynomial ℝ) {η : ℝ}
    (hη : 0 < η) (hG : G.eval 1 = 1) (hH : H.eval 1 = 1)
    (hbg : factorialCumulant₂ H = 0) (hs : factorialCumulant₂ G < 0) :
    factorialCumulant₂ (attenuate G η * H) < 0 := by
  rw [factorialCumulant₂_loss_background G H η hG hH, hbg, add_zero]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos hη) hs

/-- The finite number-state input has second factorial cumulant `-n`. -/
theorem fockLoss_factorialCumulant₂ (n : ℕ) (η : ℝ) :
    factorialCumulant₂ (fockLossGeneratingPolynomial n η) = -(n : ℝ) * η ^ 2 := by
  unfold factorialCumulant₂ firstFactorialMoment secondFactorialMoment
  rw [fockLossGeneratingPolynomial_factorial, fockLossGeneratingPolynomial_mean]
  ring

/-- A zero-cumulant independent background leaves the number-state signal
sub-Poissonian after any positive transmissivity. -/
theorem fockLoss_background_subPoissonian (n : ℕ) (η : ℝ) (H : Polynomial ℝ)
    (hn : 0 < n) (hη : 0 < η) (hH : H.eval 1 = 1)
    (hbg : factorialCumulant₂ H = 0) :
    factorialCumulant₂ (attenuate (fockLossGeneratingPolynomial n 1) η * H) < 0 := by
  apply subPoissonian_loss_background _ _ hη
    (fockLossGeneratingPolynomial_normalized n 1) hH hbg
  rw [fockLoss_factorialCumulant₂]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := mul_pos hn' (sq_pos_of_pos hη)
  linarith

end

end InfoGeometry.Probability.LossBackgroundInference
