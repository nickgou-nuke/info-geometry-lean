/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false

/-!
# Qubit Petz metrics on a spectral Bloch disk

This finite spectral specialization reuses the repository's arithmetic,
logarithmic, and harmonic mean metrics. The state is diagonal in its spectral
basis and the variation is the explicit self-adjoint trace-zero matrix
`½ [[dz, dx], [dx, -dz]]`. Thus the results describe the two-dimensional
radial/tangential plane in that basis. They do not assert rotational covariance
or a formula on the full three-dimensional Bloch ball.
-/

noncomputable section

open Matrix
open Filter
open scoped Topology
open InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
open KuboMoriBogoliubov

namespace InfoGeometry.QuantumGeometry.QubitPetzRadialMetric

/-- Faithful diagonal qubit spectrum with eigenvalues `(1 ± r) / 2`. -/
def spectralQubitState (r : ℝ) (hr : |r| < 1) : FaithfulDensityState (Fin 2) where
  eigenvalues i := if i = 0 then (1 + r) / 2 else (1 - r) / 2
  p_pos := by
    intro i
    fin_cases i <;> simp
    · have h := abs_lt.mp hr
      linarith
    · have h := abs_lt.mp hr
      linarith
  p_sum := by
    simp only [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
    ring

/-- Radial (`dz`) and tangential (`dx`) variation in the eigenbasis. -/
def blochVariation (dx dz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then (dz / 2 : ℝ) else (dx / 2 : ℝ)
    else if j = 0 then (dx / 2 : ℝ)
    else ((-dz / 2 : ℝ) : ℂ)

/-- The displayed variation is self-adjoint and trace zero. -/
theorem blochVariation_selfAdjoint_traceZero (dx dz : ℝ) :
    star (blochVariation dx dz) = blochVariation dx dz ∧
      Matrix.trace (blochVariation dx dz) = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [blochVariation]
  · simp [blochVariation]
    ring

/-- The SLD spectral metric on the qubit radial/tangential plane. -/
theorem sld_qubit_bloch_formula (r dx dz : ℝ) (hr : |r| < 1) :
    sldTangentMetric (spectralQubitState r hr) (blochVariation dx dz) =
      dz ^ 2 / (1 - r ^ 2) + dx ^ 2 := by
  simp [sldTangentMetric, blochVariation, spectralQubitState, arithMean,
    Fin.sum_univ_succ, Complex.normSq_ofReal]
  have hr' := abs_lt.mp hr
  have hplus : 1 + r ≠ 0 := by linarith
  have hminus : 1 - r ≠ 0 := by linarith
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hplus, hminus, hden]
  ring_nf

/-- The RLD spectral metric on the qubit radial/tangential plane. -/
theorem rld_qubit_bloch_formula (r dx dz : ℝ) (hr : |r| < 1) :
    rldTangentMetric (spectralQubitState r hr) (blochVariation dx dz) =
      dz ^ 2 / (1 - r ^ 2) + dx ^ 2 / (1 - r ^ 2) := by
  simp [rldTangentMetric, blochVariation, spectralQubitState, harmonicMean,
    Fin.sum_univ_succ, Complex.normSq_ofReal]
  have hr' := abs_lt.mp hr
  have hplus : 1 + r ≠ 0 := by linarith
  have hminus : 1 - r ≠ 0 := by linarith
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hplus, hminus, hden]
  ring_nf

/-- The logarithmic mean of the qubit eigenvalues in regular `artanh` form. -/
theorem logMean_qubit_eigenvalues {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    logMean ((1 + r) / 2) ((1 - r) / 2) = r / (2 * Real.artanh r) := by
  have hdomain : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hp : 0 < (1 + r) / 2 := by positivity
  have hq : 0 < (1 - r) / 2 := by linarith
  have hne : (1 + r) / 2 ≠ (1 - r) / 2 := by linarith
  have hnum : (1 + r) / 2 - (1 - r) / 2 = r := by ring
  have hArtanh : Real.artanh r =
      1 / 2 * Real.log ((1 + r) / (1 - r)) :=
    Real.artanh_eq_half_log ⟨by linarith [hdomain.1], by linarith [hdomain.2]⟩
  have hlogs :
      Real.log ((1 + r) / 2) - Real.log ((1 - r) / 2) =
        2 * Real.artanh r := by
    rw [← Real.log_div hp.ne' hq.ne']
    have hratio : ((1 + r) / 2) / ((1 - r) / 2) =
        (1 + r) / (1 - r) := by field_simp
    rw [hratio]
    calc
      Real.log ((1 + r) / (1 - r)) =
          2 * (1 / 2 * Real.log ((1 + r) / (1 - r)) : ℝ) := by ring
      _ = 2 * Real.artanh r := by rw [← hArtanh]
  unfold logMean
  rw [ite_eq_right hne, hnum, hlogs]

/-- The BKM spectral metric on the qubit radial/tangential plane, for `0 < r < 1`.
The regular extension at `r = 0` is intentionally a separate theorem. -/
theorem bkm_qubit_bloch_formula (r dx dz : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    bkmTangentMetric (spectralQubitState r (by
        rw [abs_of_pos hr0]
        exact hr1))
        (blochVariation dx dz) =
      dz ^ 2 / (1 - r ^ 2) + (Real.artanh r / r) * dx ^ 2 := by
  have hpp : logMean ((1 + r) / 2) ((1 + r) / 2) = (1 + r) / 2 := by
    simp [logMean]
  have hqq : logMean ((1 - r) / 2) ((1 - r) / 2) = (1 - r) / 2 := by
    simp [logMean]
  have hpq := logMean_qubit_eigenvalues hr0 hr1
  have hqp : logMean ((1 - r) / 2) ((1 + r) / 2) =
      r / (2 * Real.artanh r) := by
    rw [logMean_symm, hpq]
  simp [bkmTangentMetric, bkmWeight_eq_logMean, blochVariation,
    spectralQubitState, Fin.sum_univ_succ, Complex.normSq_ofReal,
    hpp, hqq, hpq, hqp]
  have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, hr1⟩
  have hplus : 1 + r ≠ 0 := by linarith
  have hminus : 1 - r ≠ 0 := by linarith
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hartanh : Real.artanh r ≠ 0 := (Real.artanh_pos hr').ne'
  field_simp [hplus, hminus, hden, hr0.ne', hartanh]
  ring_nf

/-- The SLD, BKM, and RLD metrics agree on the diagonal (radial) qubit
variation, where the variation commutes with the spectral state. -/
theorem petz_metrics_agree_radial_qubit
    (r dz : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    sldTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr0]; exact hr1))
        (blochVariation 0 dz) =
      bkmTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr0]; exact hr1))
        (blochVariation 0 dz) ∧
      bkmTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr0]; exact hr1))
        (blochVariation 0 dz) =
      rldTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr0]; exact hr1))
        (blochVariation 0 dz) := by
  have hr : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  rw [sld_qubit_bloch_formula r 0 dz hr,
    bkm_qubit_bloch_formula r 0 dz hr0 hr1,
    rld_qubit_bloch_formula r 0 dz hr]
  simp

/-- BKM formula including the isotropic origin, where the piecewise ratio is
assigned its standard value `1`. This statement proves the metric value at the
origin, not continuity of the ratio there. -/
theorem bkm_qubit_bloch_formula_at_or_from_origin
    (r dx dz : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bkmTangentMetric
        (spectralQubitState r (by
          rw [abs_of_nonneg hr0]
          exact hr1))
        (blochVariation dx dz) =
      dz ^ 2 / (1 - r ^ 2) +
        (if r = 0 then 1 else Real.artanh r / r) * dx ^ 2 := by
  by_cases hrzero : r = 0
  · subst r
    simp [bkmTangentMetric, bkmWeight_eq_logMean, blochVariation,
      spectralQubitState, Fin.sum_univ_succ, Complex.normSq_ofReal,
      logMean, nsmul_eq_mul]
    field_simp
    noncomm_ring
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrzero)
    rw [bkm_qubit_bloch_formula r dx dz hrpos hr1]
    simp [hrzero]

private lemma hasDerivAt_comp_real {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f (g t)) (f' * g') x :=
  hf.comp x hg

/-- The BKM tangential coefficient has the continuous value `1` at the
isotropic state. The proof uses the derivative of `artanh` at zero and the
derivative characterization of the punctured limit. -/
theorem artanh_ratio_tendsto_one :
    Tendsto (fun r : ℝ => if r = 0 then 1 else Real.artanh r / r)
      (𝓝 0) (𝓝 1) := by
  have hquot : HasDerivAt
      (fun x : ℝ => (1 + x) / (1 - x)) 2 0 := by
    have h := (((hasDerivAt_id 0).const_add 1).div
      ((hasDerivAt_id 0).const_sub 1) (by norm_num : (1 - 0 : ℝ) ≠ 0))
    convert h using 1
    · funext x
      simp only [Pi.div_apply]
      simp
    · norm_num
  have hsqrt : HasDerivAt
      (fun x : ℝ => Real.sqrt ((1 + x) / (1 - x))) 1 0 := by
    convert hquot.sqrt (by norm_num : ((1 + 0) / (1 - 0) : ℝ) ≠ 0) using 1
    all_goals norm_num
  have hartanh : HasDerivAt Real.artanh 1 0 := by
    have hbase : Real.sqrt ((1 + 0) / (1 - 0) : ℝ) = 1 := by norm_num
    have hlog_at : HasDerivAt Real.log (1 : ℝ) (Real.sqrt ((1 + 0) / (1 - 0) : ℝ)) := by
      rw [hbase]
      simpa only [inv_one] using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
    have hlog := hasDerivAt_comp_real (f := Real.log)
      (g := fun x : ℝ => Real.sqrt ((1 + x) / (1 - x))) hlog_at hsqrt
    rw [one_mul] at hlog
    change HasDerivAt
      (fun x : ℝ => Real.log (Real.sqrt ((1 + x) / (1 - x)))) 1 0
    exact hlog
  have hlim : Tendsto (fun r : ℝ => Real.artanh r / r)
      (𝓝[≠] 0) (𝓝 1) := by
    convert hartanh.tendsto_slope_zero using 1
    · funext r
      simp [div_eq_mul_inv, mul_comm, Real.artanh_zero]
  let f : ℝ → ℝ := fun r => if r = 0 then 1 else Real.artanh r / r
  have hpunct : Tendsto
      f
      (𝓝[≠] 0) (𝓝 1) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := by simpa using hr
    simp [f, hr0]
  have hzero : f 0 = 1 := by simp [f]
  have hdecomp : (𝓝 0 : Filter ℝ) = pure 0 ⊔ 𝓝[({0}ᶜ : Set ℝ)] 0 := by
    exact (pure_sup_nhdsNE (0 : ℝ)).symm
  rw [hdecomp]
  apply tendsto_sup.mpr
  constructor
  · simpa [hzero] using tendsto_pure_nhds f (0 : ℝ)
  · exact hpunct

/-- The finite two-level Gibbs spectrum in inverse-temperature coordinate.
The coordinate ranges over all real values, including negative values and
zero; the partition function is finite because this carrier has two levels. -/
def spectralQubitGibbsState (β : ℝ) : FaithfulDensityState (Fin 2) :=
  spectralQubitState (Real.tanh β)
    (by
      rw [abs_lt]
      exact ⟨Real.neg_one_lt_tanh β, Real.tanh_lt_one β⟩)

/-- At zero inverse temperature the two-level Gibbs state is maximally mixed. -/
theorem spectralQubitGibbsState_at_zero :
    (spectralQubitGibbsState 0).eigenvalues = fun _ => (1 / 2 : ℝ) := by
  funext i
  fin_cases i <;> simp [spectralQubitGibbsState, spectralQubitState]

/-- A nonzero tangential qubit variation separates the SLD and BKM metrics
away from the isotropic state. -/
theorem sld_lt_bkm_tangential_qubit
    (r dx : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hdx : dx ≠ 0) :
    sldTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr0]; exact hr1))
        (blochVariation dx 0) <
      bkmTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr0]; exact hr1))
        (blochVariation dx 0) := by
  have hr : |r| < 1 := by rw [abs_of_pos hr0]; exact hr1
  let ρ := spectralQubitState r hr
  let X := blochVariation dx 0
  have hle := (petz_monotone_metric_hierarchy ρ X).1
  have heig : ρ.eigenvalues 0 ≠ ρ.eigenvalues 1 := by
    simp [ρ, spectralQubitState]
    linarith
  have hnotcomm : diagDensityMatrix ρ * X ≠ X * diagDensityMatrix ρ := by
    intro hcomm
    have hzero := (diagDensityMatrix_commutes_iff ρ X).mp hcomm 0 1 heig
    have hcomplex : ((dx / 2 : ℝ) : ℂ) = 0 := by
      simpa [X, blochVariation] using hzero
    have hreal : dx / 2 = 0 := by exact_mod_cast hcomplex
    exact hdx (by linarith)
  have hne : sldTangentMetric ρ X ≠ bkmTangentMetric ρ X := by
    intro heq
    exact hnotcomm ((sld_eq_bkm_iff_commutes ρ X).mp heq)
  exact lt_of_le_of_ne hle hne

end InfoGeometry.QuantumGeometry.QubitPetzRadialMetric
