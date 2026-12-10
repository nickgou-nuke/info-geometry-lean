/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.SphericalVMFExponentialFamily
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

set_option autoImplicit false

namespace InfoGeometry.LLM.SphericalVMF

open MeasureTheory ProbabilityTheory Metric Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

section NaturalParameterLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable (σ : Measure (UnitSphere E)) [IsProbabilityMeasure σ]

/-- Exponential tilting is additive in the natural parameter. -/
theorem law_tilted_spinObservable (θ v : E) (t : ℝ) :
    (law σ θ).tilted (fun s => t * spinObservable v s) =
      law σ (θ + t • v) := by
  have hθ : Integrable (fun s => Real.exp (spinObservable θ s)) σ := by
    simpa using integrable_exp_mul_spinObservable σ 1 θ
  unfold law
  rw [MeasureTheory.tilted_tilted hθ]
  congr 1
  funext s
  simp [spinObservable, inner_add_left, inner_smul_left]

/-- Differentiation under the finite spherical integral for a mixed linear
moment along a natural-parameter line. -/
theorem hasDerivAt_integral_spinObservable_mul_exp
    (θ u v : E) (t : ℝ) :
    HasDerivAt
      (fun r => ∫ s, spinObservable u s *
        Real.exp (r * spinObservable v s) ∂(law σ θ))
      (∫ s, spinObservable u s * spinObservable v s *
        Real.exp (t * spinObservable v s) ∂(law σ θ)) t := by
  let F : ℝ → UnitSphere E → ℝ := fun r s =>
    spinObservable u s * Real.exp (r * spinObservable v s)
  let F' : ℝ → UnitSphere E → ℝ := fun r s =>
    spinObservable u s * spinObservable v s *
      Real.exp (r * spinObservable v s)
  let B : ℝ := ‖u‖ * ‖v‖ * Real.exp ((|t| + 1) * ‖v‖)
  have hF_meas : ∀ᶠ r in 𝓝 t,
      AEStronglyMeasurable (F r) (law σ θ) := by
    filter_upwards with r
    have hcont : Continuous (F r) := by
      dsimp [F]
      exact (continuous_spinObservable u).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_spinObservable v)))
    exact hcont.aestronglyMeasurable
  have hF_int : Integrable (F t) (law σ θ) := by
    have hcont : Continuous (F t) := by
      dsimp [F]
      exact (continuous_spinObservable u).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_spinObservable v)))
    apply Integrable.of_bound hcont.aestronglyMeasurable
      (‖u‖ * Real.exp (|t| * ‖v‖))
    filter_upwards with s
    dsimp [F]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hY := abs_spinObservable_le_norm v s
    have hX := abs_spinObservable_le_norm u s
    have hexp : Real.exp (t * spinObservable v s) ≤
        Real.exp (|t| * ‖v‖) := by
      apply Real.exp_le_exp.mpr
      calc t * spinObservable v s ≤ |t * spinObservable v s| := le_abs_self _
        _ = |t| * |spinObservable v s| := abs_mul _ _
        _ ≤ |t| * ‖v‖ := mul_le_mul_of_nonneg_left hY (abs_nonneg _)
    calc
      |spinObservable u s| * Real.exp (t * spinObservable v s)
          ≤ ‖u‖ * Real.exp (|t| * ‖v‖) := by
              exact mul_le_mul hX hexp (le_of_lt (Real.exp_pos _)) (norm_nonneg _)
      _ = ‖u‖ * Real.exp (|t| * ‖v‖) := rfl
  have hF'_meas : AEStronglyMeasurable (F' t) (law σ θ) := by
    have hcont : Continuous (F' t) := by
      dsimp [F']
      exact ((continuous_spinObservable u).mul
          (continuous_spinObservable v)).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_spinObservable v)))
    exact hcont.aestronglyMeasurable
  have hbound : ∀ᵐ s ∂(law σ θ), ∀ r ∈ Metric.ball t 1,
      ‖F' r s‖ ≤ B := by
    filter_upwards with s
    intro r hr
    dsimp [F', B]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hr' : |r - t| < 1 := by
      simpa [Real.dist_eq] using hr
    have hrbound : |r| ≤ |t| + 1 := by
      calc
        |r| = |(r - t) + t| := by congr 1; ring
        _ ≤ |r - t| + |t| := abs_add_le _ _
        _ ≤ 1 + |t| := add_le_add (le_of_lt hr') le_rfl
        _ = |t| + 1 := by ring
    have hY := abs_spinObservable_le_norm v s
    have hX := abs_spinObservable_le_norm u s
    have hexp : Real.exp (r * spinObservable v s) ≤
        Real.exp ((|t| + 1) * ‖v‖) := by
      apply Real.exp_le_exp.mpr
      calc
        r * spinObservable v s ≤ |r * spinObservable v s| := le_abs_self _
        _ = |r| * |spinObservable v s| := abs_mul _ _
        _ ≤ (|t| + 1) * ‖v‖ :=
          mul_le_mul hrbound hY (abs_nonneg _) (add_nonneg (abs_nonneg _) zero_le_one)
    calc
      |spinObservable u s| * |spinObservable v s| *
          Real.exp (r * spinObservable v s)
          ≤ ‖u‖ * ‖v‖ * Real.exp ((|t| + 1) * ‖v‖) := by
              gcongr
      _ = ‖u‖ * ‖v‖ * Real.exp ((|t| + 1) * ‖v‖) := rfl
  have hBint : Integrable (fun _ : UnitSphere E => B) (law σ θ) :=
    integrable_const B
  have hdiff : ∀ᵐ s ∂(law σ θ), ∀ r ∈ Metric.ball t 1,
      HasDerivAt (fun q => F q s) (F' r s) r := by
    filter_upwards with s
    intro r hr
    have hlin : HasDerivAt (fun q : ℝ => q * spinObservable v s)
        (spinObservable v s) r := by
      simpa using (hasDerivAt_id r).mul_const (spinObservable v s)
    have hexp := hlin.exp
    dsimp [F, F']
    convert HasDerivAt.const_mul (spinObservable u s) hexp using 1
    ring
  obtain ⟨_, hderiv⟩ :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds t zero_lt_one) hF_meas hF_int hF'_meas hbound hBint hdiff
  simpa [F, F'] using hderiv

/-- Expectations along a natural-parameter line are normalized exponential
moments with respect to the original law. -/
theorem integral_shift_eq_normalized_exponential_moment
    (θ v : E) (t : ℝ) (g : UnitSphere E → ℝ) :
    (∫ s, g s ∂(law σ (θ + t • v))) =
      (∫ s, Real.exp (t * spinObservable v s) * g s ∂(law σ θ)) /
        ProbabilityTheory.mgf (spinObservable v) (law σ θ) t := by
  rw [← law_tilted_spinObservable σ θ v t,
    ProbabilityTheory.integral_tilted_mul_eq_mgf]
  simp only [smul_eq_mul, ProbabilityTheory.mgf]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with s
  ring

/-- The response Jacobian along a natural-parameter line is the mixed
covariance of its tested and transported directions. -/
theorem hasDerivAt_inner_response_line_eq_covarianceHessian
    (θ u v : E) (t : ℝ) :
    HasDerivAt (fun r => ⟪u, response σ (θ + r • v)⟫)
      (covarianceHessian σ (θ + t • v) u v) t := by
  let X : UnitSphere E → ℝ := spinObservable v
  let N : ℝ → ℝ := fun r =>
    ∫ s, spinObservable u s * Real.exp (r * X s) ∂(law σ θ)
  let D : ℝ → ℝ := ProbabilityTheory.mgf X (law σ θ)
  let A : ℝ :=
    ∫ s, spinObservable u s * spinObservable v s *
      Real.exp (t * spinObservable v s) ∂(law σ θ)
  let B : ℝ :=
    ∫ s, spinObservable u s * Real.exp (t * spinObservable v s)
      ∂(law σ θ)
  let C : ℝ :=
    ∫ s, spinObservable v s * Real.exp (t * spinObservable v s)
      ∂(law σ θ)
  let Z : ℝ := ProbabilityTheory.mgf (spinObservable v) (law σ θ) t
  have hN : HasDerivAt N A t := by
    simpa [N, X, A] using hasDerivAt_integral_spinObservable_mul_exp σ θ u v t
  have ht : t ∈ interior
      (ProbabilityTheory.integrableExpSet X (law σ θ)) := by
    simpa [X] using mem_interior_integrableExpSet_spinObservable (law σ θ) v t
  have hD : HasDerivAt D C t := by
    simpa [D, X, C] using ProbabilityTheory.hasDerivAt_mgf ht
  have hDpos : 0 < D t :=
    ProbabilityTheory.mgf_pos
      (ProbabilityTheory.integrable_of_mem_integrableExpSet
        (interior_subset ht))
  have hresponse (r : ℝ) :
      ⟪u, response σ (θ + r • v)⟫ = N r / D r := by
    rw [← integral_spinObservable_eq_inner_response σ (θ + r • v) u]
    rw [integral_shift_eq_normalized_exponential_moment σ θ v r
      (spinObservable u)]
    have hnum :
        (∫ s, Real.exp (r * spinObservable v s) * spinObservable u s
          ∂(law σ θ)) =
        ∫ s, spinObservable u s * Real.exp (r * spinObservable v s)
          ∂(law σ θ) := by
      apply integral_congr_ae
      filter_upwards with s
      ring
    rw [hnum]
  have hquot := hN.div hD hDpos.ne'
  have hmoment :
      (∫ s, Real.exp (t * spinObservable v s) *
          (spinObservable u s * spinObservable v s) ∂(law σ θ)) = A := by
    apply integral_congr_ae
    filter_upwards with s
    ring
  have hmeanU :
      (∫ s, Real.exp (t * spinObservable v s) * spinObservable u s
        ∂(law σ θ)) = B := by
    apply integral_congr_ae
    filter_upwards with s
    ring
  have hmeanV :
      (∫ s, Real.exp (t * spinObservable v s) * spinObservable v s
        ∂(law σ θ)) = C := by
    apply integral_congr_ae
    filter_upwards with s
    ring
  have hcov :
      covarianceHessian σ (θ + t • v) u v = A / Z - (B / Z) * (C / Z) := by
    rw [covarianceHessian, ProbabilityTheory.covariance_eq_sub
      (spinObservable_memLp_two (law σ (θ + t • v)) u)
      (spinObservable_memLp_two (law σ (θ + t • v)) v)]
    change (∫ s, spinObservable u s * spinObservable v s
        ∂(law σ (θ + t • v))) -
      (∫ s, spinObservable u s ∂(law σ (θ + t • v))) *
        (∫ s, spinObservable v s ∂(law σ (θ + t • v))) = _
    rw [integral_shift_eq_normalized_exponential_moment σ θ v t
        (fun s => spinObservable u s * spinObservable v s),
      integral_shift_eq_normalized_exponential_moment σ θ v t
        (spinObservable u),
      integral_shift_eq_normalized_exponential_moment σ θ v t
        (spinObservable v)]
    dsimp [Z]
    rw [hmoment, hmeanU, hmeanV]
  have hquot' : HasDerivAt (N / D) ((A * Z - B * C) / Z ^ 2) t := by
    apply hquot.congr_deriv
    simp [N, B, Z, D, X]
  have hcoeff : (A * Z - B * C) / Z ^ 2 =
      covarianceHessian σ (θ + t • v) u v := by
    calc
      (A * Z - B * C) / Z ^ 2 = A / Z - (B / Z) * (C / Z) := by
        field_simp [show Z ≠ 0 from hDpos.ne']
      _ = covarianceHessian σ (θ + t • v) u v := hcov.symm
  have hfun :
      (fun r => ⟪u, response σ (θ + r • v)⟫) = N / D := funext hresponse
  rw [hfun]
  exact hquot'.congr_deriv hcoeff

/-- A tested component of the spherical response is Lipschitz along every
natural-parameter line, with the mixed covariance bound as its derivative
bound. -/
theorem abs_sub_inner_response_line_le
    (θ u v : E) (a b : ℝ) :
    |⟪u, response σ (θ + b • v)⟫ -
      ⟪u, response σ (θ + a • v)⟫| ≤
        ‖u‖ * ‖v‖ * |b - a| := by
  let f : ℝ → ℝ := fun r => ⟪u, response σ (θ + r • v)⟫
  have hdiff : ∀ r ∈ Set.univ, DifferentiableAt ℝ f r := by
    intro r _
    change DifferentiableAt ℝ (fun r => ⟪u, response σ (θ + r • v)⟫) r
    exact (hasDerivAt_inner_response_line_eq_covarianceHessian
      σ θ u v r).differentiableAt
  have hbound : ∀ r ∈ Set.univ, ‖deriv f r‖ ≤ ‖u‖ * ‖v‖ := by
    intro r _
    change ‖deriv (fun r => ⟪u, response σ (θ + r • v)⟫) r‖ ≤ _
    rw [Real.norm_eq_abs]
    rw [(hasDerivAt_inner_response_line_eq_covarianceHessian σ θ u v r).deriv]
    exact (covarianceHessian_abs_le_norm_mul σ (θ + r • v) u v).trans_eq
      (by ring)
  have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (s := (Set.univ : Set ℝ)) (f := f) (x := a) (y := b) hdiff hbound
    (Set.mem_univ a) (Set.mem_univ b)
  simpa [f, Real.norm_eq_abs, mul_assoc] using hmv

/-- The spherical exponential-family mean is globally one-Lipschitz in its
natural parameter. -/
theorem norm_response_sub_le (θ₁ θ₂ : E) :
    ‖response σ θ₂ - response σ θ₁‖ ≤ ‖θ₂ - θ₁‖ := by
  let δ : E := θ₂ - θ₁
  let w : E := response σ θ₂ - response σ θ₁
  have hsec := abs_sub_inner_response_line_le σ θ₁ w δ 0 1
  have hbase : θ₁ + 0 • δ = θ₁ := by simp
  have htarget : θ₁ + 1 • δ = θ₂ := by
    dsimp [δ]
    module
  have hsec' : |⟪w, response σ θ₂⟫ - ⟪w, response σ θ₁⟫| ≤
      ‖w‖ * ‖θ₂ - θ₁‖ := by
    simpa [hbase, htarget, δ] using hsec
  have hinner :
      ⟪w, response σ θ₂⟫ - ⟪w, response σ θ₁⟫ = ⟪w, w⟫ := by
    dsimp [w]
    simp only [inner_sub_left, inner_sub_right]
  rw [hinner, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hsec'
  by_cases hw : ‖w‖ = 0
  · simp [w, hw]
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have hmul : ‖w‖ * ‖w‖ ≤ ‖w‖ * ‖θ₂ - θ₁‖ := by
      simpa [pow_two, mul_comm] using hsec'
    have hnorm := le_of_mul_le_mul_left hmul hwpos
    simpa [w] using hnorm

/-- At every point of a natural-parameter line, the derivative of the log partition
is the corresponding projected mean spin. -/
theorem deriv_directionalPotential_eq_inner_response (θ v : E) (t : ℝ) :
    deriv (directionalPotential σ θ v) t =
      ⟪v, response σ (θ + t • v)⟫ := by
  have hfun : directionalPotential σ θ v =
      ProbabilityTheory.cgf (spinObservable v) (law σ θ) := by
    funext r
    exact directionalPotential_eq_cgf σ θ v r
  rw [hfun]
  have ht : t ∈ interior
      (ProbabilityTheory.integrableExpSet (spinObservable v) (law σ θ)) :=
    mem_interior_integrableExpSet_spinObservable (law σ θ) v t
  have hder := ProbabilityTheory.integral_tilted_mul_self
    (μ := law σ θ) (X := spinObservable v) (t := t) ht
  calc
    deriv (ProbabilityTheory.cgf (spinObservable v) (law σ θ)) t =
        ∫ s, spinObservable v s ∂
          ((law σ θ).tilted (fun s => t * spinObservable v s)) := by
      simpa using hder.symm
    _ = ∫ s, spinObservable v s ∂(law σ (θ + t • v)) := by
      rw [law_tilted_spinObservable σ θ v t]
    _ = ⟪v, response σ (θ + t • v)⟫ :=
      integral_spinObservable_eq_inner_response σ (θ + t • v) v

/-- Projected mean spin along a natural-parameter line. -/
noncomputable def projectedResponseLine (θ v : E) (t : ℝ) : ℝ :=
  ⟪v, response σ (θ + t • v)⟫

/-- The directional Jacobian of the response is the directional covariance. -/
theorem deriv_projectedResponseLine_zero_eq_covarianceHessian (θ v : E) :
    deriv (projectedResponseLine σ θ v) 0 =
      covarianceHessian σ θ v v := by
  have hline : projectedResponseLine σ θ v =
      deriv (directionalPotential σ θ v) := by
    funext t
    exact (deriv_directionalPotential_eq_inner_response σ θ v t).symm
  rw [hline]
  have hsecond :=
    iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian σ θ v
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
    iteratedDeriv_one] at hsecond
  exact hsecond

/-- Directional cumulants of the spherical sufficient statistic. -/
noncomputable def directionalCumulant (n : ℕ) (θ v : E) : ℝ :=
  iteratedDeriv n (directionalPotential σ θ v) 0

@[simp] theorem directionalCumulant_one (θ v : E) :
    directionalCumulant σ 1 θ v = ⟪v, response σ θ⟫ := by
  simpa [directionalCumulant] using
    deriv_directionalPotential_zero_eq_inner_response σ θ v

@[simp] theorem directionalCumulant_two (θ v : E) :
    directionalCumulant σ 2 θ v = covarianceHessian σ θ v v := by
  simpa [directionalCumulant] using
    iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian σ θ v

/-- The second directional derivative of the mean response is the third
log-partition cumulant, not the covariance. -/
theorem iteratedDeriv_two_projectedResponseLine_zero_eq_cumulant_three
    (θ v : E) :
    iteratedDeriv 2 (projectedResponseLine σ θ v) 0 =
      directionalCumulant σ 3 θ v := by
  have hline : projectedResponseLine σ θ v =
      deriv (directionalPotential σ θ v) := by
    funext t
    exact (deriv_directionalPotential_eq_inner_response σ θ v t).symm
  rw [hline]
  unfold directionalCumulant
  exact (congrFun (iteratedDeriv_succ'
    (n := 2) (f := directionalPotential σ θ v)) 0).symm

end NaturalParameterLine

section FieldParameterLine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Log-partition increment when the parameter is written as `θ = β • h`. -/
noncomputable def vmfFieldDirectionalPotential
    (β : ℝ) (h v : E) (t : ℝ) : ℝ :=
  vmfLogPartition μ β (h + t • v) - vmfLogPartition μ β h

/-- The vector-valued vMF response is globally Lipschitz in the field, with
constant `|β|`. This follows from the covariance bound for the natural
parameter response after the linear reparameterization `h ↦ β • h`. -/
theorem norm_vmfResponse_sub_le (β : ℝ) (h₁ h₂ : E) :
    ‖vmfResponse μ β h₂ - vmfResponse μ β h₁‖ ≤
      |β| * ‖h₂ - h₁‖ := by
  have h := norm_response_sub_le (vmfBaseMeasure μ) (β • h₁) (β • h₂)
  simpa [vmfResponse, ← smul_sub, norm_smul, Real.norm_eq_abs] using h

/-- Reparameterizing by the field multiplies the natural direction by `β`. -/
theorem vmfFieldDirectionalPotential_eq_directionalPotential
    (β : ℝ) (h v : E) :
    vmfFieldDirectionalPotential μ β h v =
      directionalPotential (vmfBaseMeasure μ) (β • h) (β • v) := by
  funext t
  simp [vmfFieldDirectionalPotential, vmfLogPartition, directionalPotential,
    smul_add, smul_smul, mul_comm]

/-- Field derivative of the vMF log partition. The factor `β` is mandatory:
`D_h log Z(β h)[v] = β * ⟪v, φ_β(h)⟫`. -/
theorem deriv_vmfFieldDirectionalPotential_eq_beta_mul_response
    (β : ℝ) (h v : E) (t : ℝ) :
    deriv (vmfFieldDirectionalPotential μ β h v) t =
      β * ⟪v, vmfResponse μ β (h + t • v)⟫ := by
  rw [vmfFieldDirectionalPotential_eq_directionalPotential μ β h v]
  simpa [vmfResponse, smul_add, smul_smul, mul_comm,
    inner_smul_left] using
    (deriv_directionalPotential_eq_inner_response
      (vmfBaseMeasure μ) (β • h) (β • v) t)

/-- At nonzero inverse temperature the vMF mean response is `β⁻¹` times the
field-gradient of the log partition. -/
theorem inner_vmfResponse_eq_inv_mul_deriv_fieldPotential
    (β : ℝ) (hβ : β ≠ 0) (h v : E) (t : ℝ) :
    ⟪v, vmfResponse μ β (h + t • v)⟫ =
      β⁻¹ * deriv (vmfFieldDirectionalPotential μ β h v) t := by
  rw [deriv_vmfFieldDirectionalPotential_eq_beta_mul_response]
  field_simp [hβ]

/-- The field Hessian of the vMF log partition has the required `β²` scaling. -/
theorem iteratedDeriv_two_vmfFieldDirectionalPotential_zero_eq_beta_sq_covariance
    (β : ℝ) (h v : E) :
    iteratedDeriv 2 (vmfFieldDirectionalPotential μ β h v) 0 =
      β ^ 2 * vmfCovarianceHessian μ β h v v := by
  rw [vmfFieldDirectionalPotential_eq_directionalPotential μ β h v]
  rw [iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian]
  simp only [vmfCovarianceHessian, covarianceHessianBilin_apply]
  rw [covarianceHessian_smul_left, covarianceHessian_smul_right]
  ring

/-- Directional field cumulants of the vMF log partition. -/
noncomputable def vmfFieldDirectionalCumulant
    (n : ℕ) (β : ℝ) (h v : E) : ℝ :=
  iteratedDeriv n (vmfFieldDirectionalPotential μ β h v) 0

@[simp] theorem vmfFieldDirectionalCumulant_one
    (β : ℝ) (h v : E) :
    vmfFieldDirectionalCumulant μ 1 β h v =
      β * ⟪v, vmfResponse μ β h⟫ := by
  unfold vmfFieldDirectionalCumulant
  rw [iteratedDeriv_one]
  simpa using deriv_vmfFieldDirectionalPotential_eq_beta_mul_response μ β h v 0

theorem vmfFieldDirectionalCumulant_eq_directionalCumulant
    (n : ℕ) (β : ℝ) (h v : E) :
    vmfFieldDirectionalCumulant μ n β h v =
      directionalCumulant (vmfBaseMeasure μ) n (β • h) (β • v) := by
  unfold vmfFieldDirectionalCumulant directionalCumulant
  rw [vmfFieldDirectionalPotential_eq_directionalPotential μ β h v]

@[simp] theorem vmfFieldDirectionalCumulant_two
    (β : ℝ) (h v : E) :
    vmfFieldDirectionalCumulant μ 2 β h v =
      β ^ 2 * vmfCovarianceHessian μ β h v v := by
  simpa [vmfFieldDirectionalCumulant] using
    iteratedDeriv_two_vmfFieldDirectionalPotential_zero_eq_beta_sq_covariance
      μ β h v

@[simp] theorem vmfPartition_zero_field (β : ℝ) :
    vmfPartition μ β (0 : E) = 1 := by
  simp [vmfPartition]

@[simp] theorem vmfPartition_zero_beta (h : E) :
    vmfPartition μ 0 h = 1 := by
  simp [vmfPartition]

end FieldParameterLine

end
end InfoGeometry.LLM.SphericalVMF
