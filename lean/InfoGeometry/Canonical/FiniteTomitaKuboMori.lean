/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.FaithfulModularDrazin
import InfoGeometry.Canonical.SouriauModularGibbs

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.FiniteTomitaKuboMori
open ModularLogarithmicMean FaithfulModularDrazin Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rhoPower (p : ι → ℝ) (t : ℝ) : Matrix ι ι ℝ := diagonal (fun i => (p i)^t)
def deltaAction (p : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (p i/p j)*X i j
def deltaHalf (p : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (Real.sqrt (p i)/Real.sqrt (p j))*X i j
def tomita (p : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (deltaHalf p X)ᵀ
def hsPair (X Y : Matrix ι ι ℝ) : ℝ :=
  ∑ ij : Mode ι, X ij.1 ij.2 * Y ij.1 ij.2

theorem rhoPower_add (p : ι → ℝ) (hp : ∀ i, 0 < p i) (s t : ℝ) :
    rhoPower p (s+t) = rhoPower p s * rhoPower p t := by
  unfold rhoPower
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact Real.rpow_add (hp i) s t

theorem rhoPower_inverse (p : ι → ℝ) (hp : ∀ i, 0 < p i) (t : ℝ) :
    rhoPower p t * rhoPower p (-t) = 1 := by
  rw [← rhoPower_add p hp, add_neg_cancel]
  simp [rhoPower]

theorem delta_native_action (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    deltaAction p X = rhoPower p 1 * X * rhoPower p (-1) := by
  ext i j
  simp [deltaAction, rhoPower, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Real.rpow_neg (hp j).le, div_eq_mul_inv]
  ring

theorem half_squared (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    deltaHalf p (deltaHalf p X) = deltaAction p X := by
  ext i j
  simp only [deltaHalf, deltaAction, Matrix.of_apply]
  rw [← mul_assoc, div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hp j).le]

/-- Real finite standard-form Tomita acts by transposition after the positive half-power. -/
theorem tomita_on_cyclic (p : ι → ℝ) (hp : ∀ i, 0 < p i) (A : Matrix ι ι ℝ) :
    tomita p (A * diagonal (fun i => Real.sqrt (p i))) =
      Aᵀ * diagonal (fun i => Real.sqrt (p i)) := by
  ext i j
  simp [tomita, deltaHalf, Matrix.mul_diagonal]
  field_simp [(Real.sqrt_pos.mpr (hp i)).ne']

theorem tomita_involutive (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    tomita p (tomita p X) = X := by
  ext i j
  simp [tomita, deltaHalf]
  field_simp [(Real.sqrt_pos.mpr (hp i)).ne', (Real.sqrt_pos.mpr (hp j)).ne']

/-- The polar relation in matrix coordinates, i.e. S* S = Delta in HS pairing. -/
theorem tomita_modular_pairing (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X Y : Matrix ι ι ℝ) :
    hsPair (tomita p X) (tomita p Y) = hsPair X (deltaAction p Y) := by
  unfold hsPair
  rw [← Equiv.sum_comp (Equiv.prodComm ι ι)]
  apply Finset.sum_congr rfl
  intro ij _
  simp [tomita, deltaHalf, deltaAction]
  calc (Real.sqrt (p ij.1)/Real.sqrt (p ij.2)*X ij.1 ij.2)*
        (Real.sqrt (p ij.1)/Real.sqrt (p ij.2)*Y ij.1 ij.2) =
      ((Real.sqrt (p ij.1))^2/(Real.sqrt (p ij.2))^2)*(X ij.1 ij.2 * Y ij.1 ij.2) := by
        simp only [div_mul_div_comm, sq, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by
        rw [Real.sq_sqrt (hp _).le, Real.sq_sqrt (hp _).le]
        simp only [mul_assoc, mul_left_comm, mul_comm]

def flatten (X : Matrix ι ι ℝ) : Mode ι → ℝ := fun ij => X ij.1 ij.2

theorem delta_flatten (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) :
    flatten (deltaAction p X) = delta p *ᵥ flatten X := by
  rw [delta_ratio p hp]
  funext ij
  simp [flatten, deltaAction, Matrix.mulVec_diagonal]

def kuboAction (p : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => logMean (p i) (p j)*X i j

theorem kubo_flatten (p : ι → ℝ) (X : Matrix ι ι ℝ) :
    flatten (kuboAction p X) = kuboMatrix p *ᵥ flatten X := by
  funext ij
  simp [flatten, kuboAction, kuboMatrix, Matrix.mulVec_diagonal]

theorem kubo_entry_integral (p : ι → ℝ) (hp : ∀ i, 0 < p i) (X : Matrix ι ι ℝ) (i j : ι) :
    kuboAction p X i j = ∫ t : ℝ in (0:ℝ)..1, (rhoPower p t * X * rhoPower p (1-t)) i j := by
  simp only [kuboAction, Matrix.of_apply, rhoPower, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [logMean_integral (hp i) (hp j), ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  ring

/-- The commuting sector gives ordinary susceptibility; off-diagonal entries
with unequal probabilities are forced to vanish. -/
theorem kubo_commuting (p : ι → ℝ) (X : Matrix ι ι ℝ)
    (h : diagonal p * X = X * diagonal p) :
    kuboAction p X = diagonal p * X := by
  ext i j
  have hh := congrArg (fun M : Matrix ι ι ℝ => M i j) h
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hh
  simp only [kuboAction, Matrix.of_apply, Matrix.diagonal_mul]
  by_cases hij : p i = p j
  · rw [← hij, logMean_same]
  · have hh' : (p i-p j)*X i j=0 := by
      rw [sub_mul, hh, mul_comm (X i j), sub_self]
    rw [(mul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr hij), mul_zero, mul_zero]

def kuboPair (p : ι → ℝ) (X Y : Matrix ι ι ℝ) : ℝ := hsPair X (kuboAction p Y)

theorem kubo_pair_symm (p : ι → ℝ) (X Y : Matrix ι ι ℝ) :
    kuboPair p X Y = kuboPair p Y X := by
  unfold kuboPair hsPair
  apply Finset.sum_congr rfl
  intro ij _
  simp [kuboAction, logMean_symm, mul_left_comm, mul_comm]

theorem kubo_pair_positive (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (X : Matrix ι ι ℝ) (hX : X ≠ 0) : 0 < kuboPair p X X := by
  have he : ∃ i j, X i j ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hX
    ext i j
    simp [hn i j]
  obtain ⟨i,j,hij⟩ := he
  unfold kuboPair hsPair
  have hh (ij : Mode ι) : X ij.1 ij.2 * kuboAction p X ij.1 ij.2 =
      logMean (p ij.1) (p ij.2)*(X ij.1 ij.2)^2 := by simp [kuboAction]; ring
  simp_rw [hh]
  exact lt_of_lt_of_le (mul_pos (logMean_pos (a := p i) (hp j)) (sq_pos_of_ne_zero hij))
    (Finset.single_le_sum (fun ij _ => mul_nonneg (logMean_pos (a := p ij.1) (hp ij.2)).le (sq_nonneg (X ij.1 ij.2)))
      (Finset.mem_univ (i,j)))

theorem kubo_diagonal_pair (p a b : ι → ℝ) :
    kuboPair p (diagonal a) (diagonal b) = ∑ i, p i*a i*b i := by
  unfold kuboPair hsPair
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [kuboAction, logMean_same, mul_assoc, mul_left_comm]
  · intro j _ h
    simp [kuboAction, Matrix.diagonal_apply, h.symm]
  · simp

open SouriauModularGibbs SouriauFiniteGibbsEquivariance

theorem kubo_gibbs_covariance [Nonempty ι] (C A B : ι → ℝ) :
    kuboPair (probability C) (diagonal (centered C A)) (diagonal (centered C B)) =
      covariance C A B := by
  rw [kubo_diagonal_pair, covariance_centered]
  unfold expectation
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Kubo–Mori susceptibility on the commuting Gibbs sector is the actual
second derivative of the Massieu potential. -/
theorem kubo_gibbs_massieu_hessian [Nonempty ι] (C A : ι → ℝ) :
    deriv (deriv (fun s => Real.log (partition (costRay C A s)))) 0 =
      kuboPair (probability C) (diagonal (centered C A)) (diagonal (centered C A)) := by
  rw [(massieu_ray_hessian C A).deriv, kubo_gibbs_covariance]

end InfoGeometry.Canonical.FiniteTomitaKuboMori
