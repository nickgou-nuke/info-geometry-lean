/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Probability.AitchisonFinite
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Analysis.LogOddsSimplexGeometry

/-!
# Binary Aitchison coordinates and log-odds geometry

The existing CLR convention uses the sum of coordinate products. Hence its
binary line element is one half of the log-odds metric. This is a coordinate
and metric identity; it supplies no experimental time evolution.
-/

noncomputable section
namespace InfoGeometry.Probability.BinaryAitchisonLogOdds

open AitchisonFinite
open InfoGeometry.Canonical.AmariBinarySimplexBridge
open InfoGeometry.Analysis.LogOddsSimplexGeometry

def binary (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) : PositiveSimplex 2 :=
  ⟨![p, 1 - p], by
    constructor
    · intro i
      fin_cases i
      · simpa using hp.1
      · simpa using sub_pos.mpr hp.2
    · simp⟩

theorem clr_binary (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    clr (binary p hp) (by decide) = ![logit p / 2, -logit p / 2] := by
  have hlog : Real.log (p / (1 - p)) = Real.log p - Real.log (1 - p) :=
    Real.log_div hp.1.ne' (sub_pos.mpr hp.2).ne'
  funext i
  fin_cases i <;> simp [clr, logMean, binary, logit, hlog] <;> ring

/-- Exact bilinear normalization in the existing Aitchison convention. -/
theorem binary_inner (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    AitchisonFinite.inner (binary p hp) (binary q hq) (by decide) =
      logit p * logit q / 2 := by
  unfold AitchisonFinite.inner
  rw [clr_binary, clr_binary]
  simp
  ring

/-- Euclidean squared separation after the CLR embedding. -/
theorem binary_clr_distance_sq (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ i : Fin 2, (clr (binary p hp) (by decide) i -
      clr (binary q hq) (by decide) i) ^ 2) = (logit p - logit q) ^ 2 / 2 := by
  rw [clr_binary, clr_binary]
  simp
  ring

/-- Squared speed of the two CLR coordinates, using actual derivatives. -/
theorem binary_clr_metric (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv (fun q => logit q / 2) p) ^ 2 +
      (deriv (fun q => -logit q / 2) p) ^ 2 =
      InfoGeometry.Probability.SimplexQuadraticResponse.logOddsMetric p / 2 := by
  have hneg : HasDerivAt (fun q => -logit q / 2)
      (-(1 / (p * (1 - p))) / 2) p := by
    simpa using ((hasDerivAt_logit hp).neg).div_const 2
  rw [((hasDerivAt_logit hp).div_const 2).deriv, hneg.deriv]
  unfold InfoGeometry.Probability.SimplexQuadraticResponse.logOddsMetric
  field_simp [hp.1.ne', (sub_pos.mpr hp.2).ne']
  ring

/-! ### Bayesian likelihood updates in log-odds and velocity coordinates -/

/-- Posterior probability for a binary prior and positive likelihoods of the
observed evidence under admission and rejection. -/
noncomputable def bayesianUpdate
    (prior likelihoodAdmission likelihoodRejection : ℝ) : ℝ :=
  prior * likelihoodAdmission /
    (prior * likelihoodAdmission +
      (1 - prior) * likelihoodRejection)

theorem one_sub_bayesianUpdate
    {prior likelihoodAdmission likelihoodRejection : ℝ}
    (hprior0 : 0 < prior) (hprior1 : prior < 1)
    (hadmission : 0 < likelihoodAdmission)
    (hrejection : 0 < likelihoodRejection) :
    1 - bayesianUpdate prior likelihoodAdmission likelihoodRejection =
      ((1 - prior) * likelihoodRejection) /
        (prior * likelihoodAdmission +
          (1 - prior) * likelihoodRejection) := by
  have hden :
      prior * likelihoodAdmission +
        (1 - prior) * likelihoodRejection ≠ 0 := by
    apply ne_of_gt
    exact add_pos (mul_pos hprior0 hadmission)
      (mul_pos (sub_pos.mpr hprior1) hrejection)
  unfold bayesianUpdate
  field_simp [hden]
  ring

/-- Positive likelihoods update prior odds by multiplication with their
likelihood ratio. -/
theorem bayesianUpdate_odds
    {prior likelihoodAdmission likelihoodRejection : ℝ}
    (hprior0 : 0 < prior) (hprior1 : prior < 1)
    (hadmission : 0 < likelihoodAdmission)
    (hrejection : 0 < likelihoodRejection) :
    bayesianUpdate prior likelihoodAdmission likelihoodRejection /
        (1 - bayesianUpdate prior likelihoodAdmission likelihoodRejection) =
      (prior / (1 - prior)) *
        (likelihoodAdmission / likelihoodRejection) := by
  rw [one_sub_bayesianUpdate hprior0 hprior1 hadmission hrejection]
  unfold bayesianUpdate
  have hden :
      prior * likelihoodAdmission +
        (1 - prior) * likelihoodRejection ≠ 0 := by
    apply ne_of_gt
    exact add_pos (mul_pos hprior0 hadmission)
      (mul_pos (sub_pos.mpr hprior1) hrejection)
  have hprior : 1 - prior ≠ 0 := ne_of_gt (sub_pos.mpr hprior1)
  have hadmission_ne : likelihoodAdmission ≠ 0 := ne_of_gt hadmission
  have hrejection_ne : likelihoodRejection ≠ 0 := ne_of_gt hrejection
  field_simp [hden, hprior, hadmission_ne, hrejection_ne]

/-- Bayes' rule is additive in natural log-odds coordinates. -/
theorem logit_bayesianUpdate
    {prior likelihoodAdmission likelihoodRejection : ℝ}
    (hprior0 : 0 < prior) (hprior1 : prior < 1)
    (hadmission : 0 < likelihoodAdmission)
    (hrejection : 0 < likelihoodRejection) :
    logit (bayesianUpdate prior likelihoodAdmission likelihoodRejection) =
      logit prior + Real.log (likelihoodAdmission / likelihoodRejection) := by
  unfold logit
  rw [bayesianUpdate_odds hprior0 hprior1 hadmission hrejection]
  exact Real.log_mul
    (ne_of_gt (div_pos hprior0 (sub_pos.mpr hprior1)))
    (ne_of_gt (div_pos hadmission hrejection))

/-- The posterior centered-velocity coordinate is Einstein addition of the
prior velocity and the velocity of the normalized likelihood pair. The
positive likelihood hypotheses are exactly what keep both coordinates inside
the open interval `(-1,1)`. -/
theorem bayesianUpdate_velocity_eq_einsteinAdd
    {prior likelihoodAdmission likelihoodRejection : ℝ}
    (hprior0 : 0 < prior) (hprior1 : prior < 1)
    (hadmission : 0 < likelihoodAdmission)
    (hrejection : 0 < likelihoodRejection) :
    2 * bayesianUpdate prior likelihoodAdmission likelihoodRejection - 1 =
      ((2 * prior - 1) +
        (likelihoodAdmission - likelihoodRejection) /
          (likelihoodAdmission + likelihoodRejection)) /
        (1 + (2 * prior - 1) *
          ((likelihoodAdmission - likelihoodRejection) /
            (likelihoodAdmission + likelihoodRejection))) := by
  let D := prior * likelihoodAdmission +
    (1 - prior) * likelihoodRejection
  let S := likelihoodAdmission + likelihoodRejection
  have hD : D ≠ 0 := ne_of_gt (by
    dsimp [D]
    exact add_pos (mul_pos hprior0 hadmission)
      (mul_pos (sub_pos.mpr hprior1) hrejection))
  have hS : S ≠ 0 := ne_of_gt (by
    dsimp [S]
    exact add_pos hadmission hrejection)
  have hE :
      1 + (2 * prior - 1) *
          ((likelihoodAdmission - likelihoodRejection) / S) = 2 * D / S := by
    dsimp [D, S]
    field_simp [hS]
    ring
  have hEne :
      1 + (2 * prior - 1) *
          ((likelihoodAdmission - likelihoodRejection) / S) ≠ 0 := by
    rw [hE]
    exact div_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hD) hS
  change 2 * (prior * likelihoodAdmission / D) - 1 =
    ((2 * prior - 1) +
      (likelihoodAdmission - likelihoodRejection) / S) /
      (1 + (2 * prior - 1) *
        ((likelihoodAdmission - likelihoodRejection) / S))
  rw [hE]
  field_simp [hD, hS]
  ring

/-- The established geodesic is an affine line in centered log-ratio coordinates. -/
theorem trajectory_clr (v ξ₀ t : ℝ) :
    clr (binary (trajectory v ξ₀ t) (trajectory_mem_Ioo v ξ₀ t)) (by decide) =
      ![v * t + ξ₀, -(v * t + ξ₀)] := by
  rw [clr_binary, trajectory_logit]
  congr 1 <;> ring

/-- The concrete stationary characteristic also solves the time-dependent
Hamilton--Jacobi equation after subtracting its constant energy. -/
theorem time_dependent_hamilton_jacobi (v t p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fun s => characteristic v p - 2 * v ^ 2 * s) t +
      hamiltonian p (deriv (fun q => characteristic v q - 2 * v ^ 2 * t) p) = 0 := by
  have ht := (hasDerivAt_const t (characteristic v p)).sub
    ((hasDerivAt_id t).const_mul (2 * v ^ 2))
  change HasDerivAt (fun s => characteristic v p - 2 * v ^ 2 * s)
    (0 - 2 * v ^ 2 * 1) t at ht
  have hp' := ((hasDerivAt_logit hp).const_mul (2 * v)).sub_const (2 * v ^ 2 * t)
  rw [ht.deriv]
  change 0 - 2 * v ^ 2 * 1 + hamiltonian p
    (deriv (fun q => 2 * v * logit q - 2 * v ^ 2 * t) p) = 0
  rw [hp'.deriv]
  have h := stationary_hamilton_jacobi v hp
  change hamiltonian p (deriv (fun q => 2 * v * logit q) p) = _ at h
  rw [((hasDerivAt_logit hp).const_mul (2 * v)).deriv] at h
  linarith

end InfoGeometry.Probability.BinaryAitchisonLogOdds
