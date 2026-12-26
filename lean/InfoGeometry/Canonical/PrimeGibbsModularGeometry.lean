/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ArithmeticLogarithmicDerivation
import InfoGeometry.Canonical.ToddBerezinianFamilyIndex

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeGibbsModularGeometry
open ArithmeticLogarithmicDerivation SouriauFiniteGibbsEquivariance SouriauModularGibbs
open FiniteTomitaKuboMori FaithfulModularDrazin ModularExponentialTodd
open ToddMaurerCartanCurvature GradedModularKuboCurvature
open Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

def gibbs (n : ι → ℕ) (β : ℝ) : ι → ℝ := probability (arithmeticCost n β)
def massieu (n : ι → ℕ) (β : ℝ) : ℝ := Real.log (partition (arithmeticCost n β))
def mean (n : ι → ℕ) (β : ℝ) : ℝ := expectation (arithmeticCost n β) (arithmeticEnergy n)
def susceptibility (n : ι → ℕ) (β : ℝ) : ℝ :=
  covariance (arithmeticCost n β) (arithmeticEnergy n) (arithmeticEnergy n)

theorem cost_shift (n : ι → ℕ) (β t : ℝ) :
    costRay (arithmeticCost n β) (arithmeticEnergy n) t = arithmeticCost n (β+t) := by
  funext i
  simp [costRay, arithmeticCost, add_mul]

theorem massieu_derivative (n : ι → ℕ) (β : ℝ) :
    HasDerivAt (massieu n) (-mean n β) β := by
  have hh := (massieu_ray_derivative (arithmeticCost n β) (arithmeticEnergy n)).comp_of_eq β
    ((hasDerivAt_id β).sub_const β) (sub_self β).symm
  simp only [mul_one] at hh
  convert hh using 1
  · funext x
    simp [massieu, cost_shift]
  · rfl

theorem mean_derivative (n : ι → ℕ) (β : ℝ) :
    HasDerivAt (mean n) (-susceptibility n β) β := by
  have hh := (expectation_ray_derivative (arithmeticCost n β) (arithmeticEnergy n)
    (arithmeticEnergy n)).comp_of_eq β ((hasDerivAt_id β).sub_const β) (sub_self β).symm
  simp only [mul_one] at hh
  convert hh using 1
  · funext x
    simp [mean, cost_shift]
  · rfl

theorem massieu_hessian (n : ι → ℕ) (β : ℝ) :
    HasDerivAt (deriv (massieu n)) (susceptibility n β) β := by
  rw [show deriv (massieu n) = fun t => -mean n t from
    funext fun t => (massieu_derivative n t).deriv]
  convert (mean_derivative n β).neg using 1
  simp

theorem hessian_nonneg (n : ι → ℕ) (β : ℝ) :
    0 ≤ deriv (deriv (massieu n)) β := by
  rw [(massieu_hessian n β).deriv]
  exact covariance_positive _ _

theorem hessian_strict (n : ι → ℕ) (β : ℝ) (i j : ι)
    (h : arithmeticEnergy n i ≠ arithmeticEnergy n j) :
    0 < deriv (deriv (massieu n)) β := by
  rw [(massieu_hessian n β).deriv]
  by_cases hi : centered (arithmeticCost n β) (arithmeticEnergy n) i = 0
  · apply covariance_strict_pos _ _ j
    intro hj
    unfold centered at hi hj
    exact h (by linarith)
  · exact covariance_strict_pos _ _ i hi

theorem hessian_kubo (n : ι → ℕ) (β : ℝ) :
    deriv (deriv (massieu n)) β =
    kuboPair (gibbs n β) (diagonal (centered (arithmeticCost n β) (arithmeticEnergy n)))
      (diagonal (centered (arithmeticCost n β) (arithmeticEnergy n))) := by
  rw [(massieu_hessian n β).deriv]
  exact (kubo_gibbs_covariance _ _ _).symm

theorem arithmetic_probability (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) (β : ℝ) (i : ι) :
    gibbs n β i = (n i : ℝ)^(-β) / partition (arithmeticCost n β) := by
  unfold gibbs probability arithmeticCost arithmeticEnergy
  rw [Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (hn i))]
  congr 2
  ring

theorem arithmetic_delta_ratio (n : ι → ℕ) (β : ℝ) (i j : ι) :
    Real.exp (gap (gibbs n β) (i,j)) =
      Real.exp (β * (arithmeticEnergy n j-arithmeticEnergy n i)) := by
  rw [show gap (gibbs n β) (i,j) = _ from arithmetic_modular_gap n β i j]

theorem gibbs_radical_modes (n : ι → ℕ) (β : ℝ) (i j : ι) :
    gap (gibbs n β) (i,j) = 0 ↔ β=0 ∨ arithmeticEnergy n i=arithmeticEnergy n j := by
  change gap (probability (arithmeticCost n β)) (i,j) = 0 ↔ _
  rw [arithmetic_modular_gap, mul_eq_zero, sub_eq_zero, eq_comm (a := arithmeticEnergy n j)]

theorem gibbs_kubo_drazin (n : ι → ℕ) (β : ℝ) :
    kuboMatrix (gibbs n β) = rightWeight (gibbs n β) *
      ((generatorDrazin (gibbs n β)).inverse * (delta (gibbs n β)-1) +
        (generatorDrazin (gibbs n β)).radical) :=
  kubo_drazin_correspondence _

theorem gibbs_todd_drazin (n : ι → ℕ) (β : ℝ) :
    spectralTodd (gap (gibbs n β)) = delta (gibbs n β) *
      (generator (gibbs n β) * (exponentialDifferenceDrazin (gibbs n β)).inverse +
        zeroProjector (gibbs n β)) := todd_drazin _

theorem gibbs_centralizer_todd (n : ι → ℕ) (β : ℝ) :
    spectralTodd (gap (gibbs n β)) * zeroProjector (gibbs n β) =
      zeroProjector (gibbs n β) := todd_radical_identity _

/-- Exact spectral trace cancellation by exchanging ordered pairs of modes. -/
theorem gibbs_gap_trace_zero (n : ι → ℕ) (β : ℝ) :
    (generator (gibbs n β)).trace = 0 := by
  simp only [generator, Matrix.trace_diagonal, gap]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]
  ring

theorem gibbs_todd_trace (n : ι → ℕ) (β : ℝ) :
    (spectralTodd (gap (gibbs n β))).trace =
      (spectralBernoulli (gap (gibbs n β))).trace := by
  have hh := congrArg Matrix.trace (spectral_todd_sub_bernoulli (gap (gibbs n β)))
  rw [Matrix.trace_sub] at hh
  change _ - _ = (generator (gibbs n β)).trace at hh
  rw [gibbs_gap_trace_zero] at hh
  linarith

theorem massieu_permutation (n m : ι → ℕ) (e : Equiv.Perm ι)
    (h : ∀ i, m (e i) = n i) (β : ℝ) :
    massieu m β = massieu n β := by
  unfold massieu
  have hc : ∀ i, arithmeticCost m β (e i) = arithmeticCost n β i + 0 := by
    intro i
    simp [arithmeticCost, arithmeticEnergy, h]
  simpa using massieu_transport (arithmeticCost n β) (arithmeticCost m β) e 0 hc

theorem susceptibility_permutation (n m : ι → ℕ) (e : Equiv.Perm ι)
    (h : ∀ i, m (e i) = n i) (β : ℝ) :
    susceptibility m β = susceptibility n β := by
  have hh : massieu m = massieu n := funext (massieu_permutation n m e h)
  rw [← (massieu_hessian m β).deriv, ← (massieu_hessian n β).deriv, hh]

end InfoGeometry.Canonical.PrimeGibbsModularGeometry
