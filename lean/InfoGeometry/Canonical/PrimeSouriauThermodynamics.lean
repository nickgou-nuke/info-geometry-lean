/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeCavityEnsembleLegendre
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.PrimeSouriauThermodynamics
open PrimeCavityEnsembleLegendre
open scoped BigOperators

namespace CavityThermo
variable (P : CavityEnsemble)
def partition (β : ℝ) : ℝ := Real.exp (P.potential β)
def energy (β : ℝ) : ℝ := -P.mean β
def entropy (β : ℝ) : ℝ := P.potential β + β * energy P β
def freeEnergy (β : ℝ) : ℝ := -P.potential β / β
def heatCapacity (β : ℝ) : ℝ := β^2 * P.hessian β
def entropyAtEnergy (U : ℝ) : ℝ := -P.dualPotential (-U)

theorem log_partition (β : ℝ) : Real.log (partition P β) = P.potential β :=
  Real.log_exp _

theorem finite_euler_partition {β : ℝ} (hβ : 0 < β) :
    partition P β = ∏ p ∈ P.primes, (1 - (p : ℝ)^(-β))⁻¹ := by
  unfold partition CavityEnsemble.potential
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro p hp
  unfold PrimeDrumScatteringAndConvexGenerator.primeCavityLogPotential
  have hh : 0 < 1 - (p : ℝ)^(-β) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (P.prime_gt_one hp) (neg_neg_of_pos hβ))
  rw [Real.exp_neg, Real.exp_log hh]

theorem energy_derivative {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (energy P) (-P.hessian β) β :=
  (P.mean_derivative hβ).neg

theorem entropy_derivative {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (entropy P) (-β * P.hessian β) β := by
  have h := (P.potential_derivative hβ).add
    ((hasDerivAt_id β).mul (energy_derivative P hβ))
  convert h using 1
  · rfl
  · simp [energy, id]

theorem first_law {β : ℝ} (hβ : 0 < β) :
    deriv (entropy P) β = β * deriv (energy P) β := by
  rw [(entropy_derivative P hβ).deriv, (energy_derivative P hβ).deriv]
  ring

theorem heat_capacity_pos {β : ℝ} (hβ : 0 < β) : 0 < heatCapacity P β :=
  mul_pos (pow_pos hβ _) (P.hessian_pos hβ)

theorem free_energy_derivative {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (freeEnergy P) (entropy P β / β^2) β := by
  have h := (P.potential_derivative hβ).neg.div (hasDerivAt_id β) hβ.ne'
  change HasDerivAt (fun x => -P.potential x / x) _ β
  convert h using 1
  · rfl
  · simp [entropy, energy, id]
    ring

theorem entropy_legendre {β : ℝ} (hβ : 0 < β) :
    entropyAtEnergy P (energy P β) = entropy P β := by
  unfold entropyAtEnergy energy entropy
  rw [neg_neg, P.dual_at_mean hβ]
  unfold CavityEnsemble.dualValue energy
  ring

theorem entropy_energy_derivative {β : ℝ} (hβ : 0 < β) :
    HasDerivAt (entropyAtEnergy P) β (energy P β) := by
  have h₀ : HasDerivAt P.dualPotential β (-(energy P β)) := by
    simpa [energy] using P.dual_derivative hβ
  have h := (h₀.comp (energy P β) ((hasDerivAt_id (energy P β)).neg)).neg
  convert h using 1
  · rfl
  · ring

end CavityThermo

/-- Coordinate coefficient of the Lie derivative of a one-dimensional metric. -/
def lieMetric (g X : ℝ → ℝ) (x : ℝ) : ℝ :=
  X x * deriv g x + 2 * g x * deriv X x

def normalizedField (g : ℝ → ℝ) (x : ℝ) : ℝ := (Real.sqrt (g x))⁻¹

theorem normalized_field_unit (g : ℝ → ℝ) {x : ℝ} (hg : 0 < g x) :
    g x * normalizedField g x ^ 2 = 1 := by
  unfold normalizedField
  rw [inv_pow, Real.sq_sqrt hg.le, mul_inv_cancel₀ hg.ne']

theorem normalized_field_killing (g : ℝ → ℝ) {x g' : ℝ}
    (hg : 0 < g x) (hd : HasDerivAt g g' x) :
    lieMetric g (normalizedField g) x = 0 := by
  have hs : Real.sqrt (g x) ≠ 0 := (Real.sqrt_pos.mpr hg).ne'
  have hX : HasDerivAt (normalizedField g) (-(g' / (2 * Real.sqrt (g x))) / (Real.sqrt (g x))^2) x :=
    (hd.sqrt hg.ne').inv hs
  unfold lieMetric
  rw [hd.deriv, hX.deriv]
  unfold normalizedField
  have hsq := Real.sq_sqrt hg.le
  field_simp [hs]
  linear_combination g' * hsq

theorem prime_hessian_differentiable (P : CavityEnsemble) {β : ℝ} (hβ : 0 < β) :
    DifferentiableAt ℝ P.hessian β := by
  unfold CavityEnsemble.hessian
  apply DifferentiableAt.fun_sum
  intro p hp
  have hp1 := P.prime_gt_one hp
  have hp0 : 0 < (p : ℝ) := lt_trans zero_lt_one hp1
  have he : (fun x : ℝ => (p : ℝ)^x) = fun x => Real.exp (x * Real.log p) := by
    funext x
    rw [Real.rpow_def_of_pos hp0]
    congr 1
    ring
  have hd : DifferentiableAt ℝ (fun x : ℝ => (p : ℝ)^x) β := by
    rw [he]
    exact ((Real.hasDerivAt_exp _).comp β ((hasDerivAt_id β).mul_const (Real.log p))).differentiableAt
  unfold PrimeDrumScatteringAndConvexGenerator.primeCavityGeneratorDensity
  exact (hd.const_mul (Real.log p ^ 2)).div ((hd.sub_const 1).pow 2)
    (pow_ne_zero 2 (sub_pos.mpr (Real.one_lt_rpow hp1 hβ)).ne')

theorem prime_fisher_killing (P : CavityEnsemble) {β : ℝ} (hβ : 0 < β) :
    lieMetric P.hessian (normalizedField P.hessian) β = 0 :=
  normalized_field_killing P.hessian (P.hessian_pos hβ)
    (prime_hessian_differentiable P hβ).hasDerivAt

end InfoGeometry.Canonical.PrimeSouriauThermodynamics
