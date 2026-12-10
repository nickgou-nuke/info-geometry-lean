/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

namespace InfoGeometry.LLM.SphericalVMF

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

noncomputable section

/-- The unit sphere in a real normed vector space. -/
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Metric.sphere (0 : E) 1

section SphereObservable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Linear spin observable associated with a natural-parameter direction. -/
def spinObservable (v : E) (s : UnitSphere E) : ℝ :=
  ⟪v, (s : E)⟫

@[simp] theorem norm_coe_unitSphere (s : UnitSphere E) : ‖(s : E)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp s.property

@[simp] theorem spinObservable_zero : spinObservable (0 : E) = 0 := by
  funext s
  simp [spinObservable]

@[simp] theorem spinObservable_add (u v : E) :
    spinObservable (u + v) = spinObservable u + spinObservable v := by
  funext s
  simp [spinObservable, inner_add_left]

@[simp] theorem spinObservable_sub (u v : E) :
    spinObservable (u - v) = spinObservable u - spinObservable v := by
  funext s
  simp [spinObservable, inner_sub_left]

@[simp] theorem spinObservable_smul (c : ℝ) (v : E) :
    spinObservable (c • v) = c • spinObservable v := by
  funext s
  simp [spinObservable, inner_smul_left]

theorem continuous_spinObservable (v : E) : Continuous (spinObservable v) := by
  unfold spinObservable
  fun_prop

theorem abs_spinObservable_le_norm (v : E) (s : UnitSphere E) :
    |spinObservable v s| ≤ ‖v‖ := by
  calc
    |spinObservable v s| ≤ ‖v‖ * ‖(s : E)‖ := by
      simpa [spinObservable] using (abs_real_inner_le_norm v (s : E))
    _ = ‖v‖ := by rw [norm_coe_unitSphere, mul_one]

theorem spinObservable_mem_Icc (v : E) (s : UnitSphere E) :
    spinObservable v s ∈ Set.Icc (-‖v‖) ‖v‖ := by
  have h := abs_spinObservable_le_norm v s
  exact ⟨neg_le_of_abs_le h, le_of_abs_le h⟩

/-- Every exponential moment of a spherical linear observable is finite. -/
theorem integrable_exp_mul_spinObservable
    (σ : Measure (UnitSphere E)) [IsFiniteMeasure σ]
    (t : ℝ) (v : E) :
    Integrable (fun s => Real.exp (t * spinObservable v s)) σ := by
  exact ProbabilityTheory.integrable_exp_mul_of_mem_Icc
    (a := -‖v‖) (b := ‖v‖)
    (continuous_spinObservable v).aemeasurable
    (Filter.Eventually.of_forall (spinObservable_mem_Icc v))

/-- The exponential-integrability domain of a spherical linear observable is all of `ℝ`. -/
theorem integrableExpSet_spinObservable_eq_univ
    (σ : Measure (UnitSphere E)) [IsFiniteMeasure σ] (v : E) :
    ProbabilityTheory.integrableExpSet (spinObservable v) σ = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  change Integrable (fun s => Real.exp (t * spinObservable v s)) σ
  exact integrable_exp_mul_spinObservable σ t v

/-- Every real parameter lies in the analytic interior of the spherical CGF domain. -/
theorem mem_interior_integrableExpSet_spinObservable
    (σ : Measure (UnitSphere E)) [IsFiniteMeasure σ] (v : E) (t : ℝ) :
    t ∈ interior (ProbabilityTheory.integrableExpSet (spinObservable v) σ) := by
  rw [integrableExpSet_spinObservable_eq_univ]
  simp

/-- The integral of the ambient spin vector exists for every finite measure on the unit sphere. -/
theorem integrable_coe_unitSphere
    [CompleteSpace E] (σ : Measure (UnitSphere E)) [IsFiniteMeasure σ] :
    Integrable (fun s : UnitSphere E => (s : E)) σ := by
  refine Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1 ?_
  filter_upwards with s
  simp

/-- Every projected spin coordinate belongs to `L²` for every finite spherical measure. -/
theorem spinObservable_memLp_two
    (σ : Measure (UnitSphere E)) [IsFiniteMeasure σ] (v : E) :
    MemLp (spinObservable v) 2 σ := by
  refine MemLp.of_bound (continuous_spinObservable v).aestronglyMeasurable ‖v‖ ?_
  exact Filter.Eventually.of_forall fun s => by
    simpa [Real.norm_eq_abs] using abs_spinObservable_le_norm v s

end SphereObservable

section HaarProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Finite rotation-invariant measure induced on the unit sphere by an additive Haar measure. -/
noncomputable def sphereHaarFinite
    (μ : Measure E) [μ.IsAddHaarMeasure] : FiniteMeasure (UnitSphere E) :=
  ⟨μ.toSphere, inferInstance⟩

/-- Canonical probability normalization of the Haar-induced unit-sphere measure. -/
noncomputable def sphereHaarProbability
    (μ : Measure E) [μ.IsAddHaarMeasure] : ProbabilityMeasure (UnitSphere E) := by
  letI : Nonempty (UnitSphere E) :=
    Set.nonempty_coe_sort.mpr (NormedSpace.sphere_nonempty.mpr zero_le_one)
  exact (sphereHaarFinite μ).normalize

@[simp] theorem sphereHaarProbability_apply_univ
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    (sphereHaarProbability μ : Measure (UnitSphere E)) Set.univ = 1 := by
  exact measure_univ

end HaarProbability

section ExponentialFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable (σ : Measure (UnitSphere E)) [IsProbabilityMeasure σ]

/-- Integral partition function of the spherical exponential family in natural parameter `θ`. -/
noncomputable def partition (θ : E) : ℝ :=
  ∫ s, Real.exp (spinObservable θ s) ∂σ

/-- Log-partition (Massieu) potential of the spherical exponential family. -/
noncomputable def logPartition (θ : E) : ℝ :=
  Real.log (partition σ θ)

/-- Normalized exponential tilt of a spherical base probability law. -/
noncomputable def law (θ : E) : Measure (UnitSphere E) :=
  σ.tilted (spinObservable θ)

instance instIsProbabilityMeasureLaw (θ : E) : IsProbabilityMeasure (law σ θ) := by
  apply MeasureTheory.isProbabilityMeasure_tilted
  simpa using integrable_exp_mul_spinObservable σ 1 θ

@[simp] theorem partition_zero : partition σ (0 : E) = 1 := by
  simp [partition, spinObservable]

@[simp] theorem logPartition_zero : logPartition σ (0 : E) = 0 := by
  simp [logPartition]

@[simp] theorem law_zero : law σ (0 : E) = σ := by
  simpa [law, spinObservable] using MeasureTheory.tilted_zero σ

/-- The spherical partition is the MGF of the linear observable at parameter `1`. -/
theorem partition_eq_mgf_one (θ : E) :
    partition σ θ = ProbabilityTheory.mgf (spinObservable θ) σ 1 := by
  simp [partition, ProbabilityTheory.mgf]

/-- Strict positivity of the spherical partition function. -/
theorem partition_pos (θ : E) : 0 < partition σ θ := by
  rw [partition_eq_mgf_one]
  exact ProbabilityTheory.mgf_pos (integrable_exp_mul_spinObservable σ 1 θ)

/-- Mean spin (magnetization response) under the tilted spherical law. -/
noncomputable def response (θ : E) : E :=
  ∫ s, (s : E) ∂(law σ θ)

/-- The mean spin remains in the closed unit ball. -/
theorem norm_response_le_one (θ : E) : ‖response σ θ‖ ≤ 1 := by
  unfold response
  have h := norm_integral_le_of_norm_le_const (f := fun s : UnitSphere E => (s : E))
    (μ := law σ θ) (C := 1)
    (Filter.Eventually.of_forall fun s : UnitSphere E => by rw [norm_coe_unitSphere])
  simpa using h

/-- A projected response is the expectation of the corresponding spin observable. -/
theorem integral_spinObservable_eq_inner_response (θ v : E) :
    (∫ s, spinObservable v s ∂(law σ θ)) = ⟪v, response σ θ⟫ := by
  simpa [spinObservable, response] using
    (integral_inner (μ := law σ θ) (integrable_coe_unitSphere (law σ θ)) v)

/-- Exact line increment of the log-partition potential. -/
noncomputable def directionalPotential (θ v : E) (t : ℝ) : ℝ :=
  logPartition σ (θ + t • v) - logPartition σ θ

/-- Tilting first by `θ` and then in direction `v` gives the ratio of spherical partitions. -/
theorem mgf_under_law_eq_partition_ratio (θ v : E) (t : ℝ) :
    ProbabilityTheory.mgf (spinObservable v) (law σ θ) t =
      partition σ (θ + t • v) / partition σ θ := by
  have htilt := MeasureTheory.integral_exp_tilted
    (μ := σ) (f := spinObservable θ)
    (g := fun s : UnitSphere E => t * spinObservable v s)
  calc
    ProbabilityTheory.mgf (spinObservable v) (law σ θ) t =
        (∫ s, Real.exp (spinObservable θ s + t * spinObservable v s) ∂σ) /
          (∫ s, Real.exp (spinObservable θ s) ∂σ) := by
            simpa [ProbabilityTheory.mgf, law] using htilt
    _ = partition σ (θ + t • v) / partition σ θ := by
          unfold partition
          congr 1
          apply integral_congr_ae
          filter_upwards with s
          congr 1
          simp [spinObservable, inner_add_left, inner_smul_left]

/-- The directional log-partition increment is exactly the CGF under the base tilted law. -/
theorem directionalPotential_eq_cgf (θ v : E) (t : ℝ) :
    directionalPotential σ θ v t =
      ProbabilityTheory.cgf (spinObservable v) (law σ θ) t := by
  unfold directionalPotential logPartition ProbabilityTheory.cgf
  rw [mgf_under_law_eq_partition_ratio]
  exact (Real.log_div (partition_pos σ (θ + t • v)).ne'
    (partition_pos σ θ).ne').symm

/-- First directional derivative of the log partition equals projected mean spin. -/
theorem deriv_directionalPotential_zero_eq_inner_response (θ v : E) :
    deriv (directionalPotential σ θ v) 0 = ⟪v, response σ θ⟫ := by
  have hfun : directionalPotential σ θ v =
      ProbabilityTheory.cgf (spinObservable v) (law σ θ) := by
    funext t
    exact directionalPotential_eq_cgf σ θ v t
  rw [hfun]
  have h0 : 0 ∈ interior
      (ProbabilityTheory.integrableExpSet (spinObservable v) (law σ θ)) :=
    mem_interior_integrableExpSet_spinObservable (law σ θ) v 0
  have hder := ProbabilityTheory.integral_tilted_mul_self
    (μ := law σ θ) (X := spinObservable v) (t := 0) h0
  calc
    deriv (ProbabilityTheory.cgf (spinObservable v) (law σ θ)) 0 =
        ∫ s, spinObservable v s ∂(law σ θ) := by
          simpa using hder.symm
    _ = ⟪v, response σ θ⟫ :=
      integral_spinObservable_eq_inner_response σ θ v

/-- Covariance bilinear form of the spherical sufficient statistic. -/
noncomputable def covarianceHessian (θ u v : E) : ℝ :=
  ProbabilityTheory.covariance (spinObservable u) (spinObservable v) (law σ θ)

theorem covarianceHessian_add_left (θ u₁ u₂ v : E) :
    covarianceHessian σ θ (u₁ + u₂) v =
      covarianceHessian σ θ u₁ v + covarianceHessian σ θ u₂ v := by
  unfold covarianceHessian
  rw [spinObservable_add]
  exact ProbabilityTheory.covariance_add_left
    (spinObservable_memLp_two (law σ θ) u₁)
    (spinObservable_memLp_two (law σ θ) u₂)
    (spinObservable_memLp_two (law σ θ) v)

theorem covarianceHessian_smul_left (θ : E) (c : ℝ) (u v : E) :
    covarianceHessian σ θ (c • u) v = c * covarianceHessian σ θ u v := by
  unfold covarianceHessian
  rw [spinObservable_smul]
  exact ProbabilityTheory.covariance_smul_left c

theorem covarianceHessian_add_right (θ u v₁ v₂ : E) :
    covarianceHessian σ θ u (v₁ + v₂) =
      covarianceHessian σ θ u v₁ + covarianceHessian σ θ u v₂ := by
  unfold covarianceHessian
  rw [spinObservable_add]
  exact ProbabilityTheory.covariance_add_right
    (spinObservable_memLp_two (law σ θ) u)
    (spinObservable_memLp_two (law σ θ) v₁)
    (spinObservable_memLp_two (law σ θ) v₂)

theorem covarianceHessian_smul_right (θ : E) (c : ℝ) (u v : E) :
    covarianceHessian σ θ u (c • v) = c * covarianceHessian σ θ u v := by
  unfold covarianceHessian
  rw [spinObservable_smul]
  exact ProbabilityTheory.covariance_smul_right c

/-- The covariance Hessian packaged as a native Mathlib bilinear form. -/
noncomputable def covarianceHessianBilin (θ : E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (covarianceHessian σ θ)
    (covarianceHessian_add_left σ θ)
    (by
      intro c u v
      simpa [smul_eq_mul] using covarianceHessian_smul_left σ θ c u v)
    (covarianceHessian_add_right σ θ)
    (by
      intro c u v
      simpa [smul_eq_mul] using covarianceHessian_smul_right σ θ c u v)

@[simp] theorem covarianceHessianBilin_apply (θ u v : E) :
    covarianceHessianBilin σ θ u v = covarianceHessian σ θ u v := rfl

/-- Symmetry of the covariance Hessian. -/
theorem covarianceHessian_symm (θ u v : E) :
    covarianceHessian σ θ u v = covarianceHessian σ θ v u := by
  exact ProbabilityTheory.covariance_comm _ _

/-- Positive semidefiniteness of the covariance Hessian. -/
theorem covarianceHessian_nonneg (θ v : E) :
    0 ≤ covarianceHessian σ θ v v := by
  rw [covarianceHessian, ProbabilityTheory.covariance_self
    (continuous_spinObservable v).aemeasurable]
  exact ProbabilityTheory.variance_nonneg _ _

/-- The covariance curvature in a direction is bounded by the squared norm of
that direction. This follows from the unit-sphere observable bound and the
variance-below-second-moment inequality. -/
theorem covarianceHessian_le_norm_sq (θ v : E) :
    covarianceHessian σ θ v v ≤ ‖v‖ ^ 2 := by
  rw [covarianceHessian, ProbabilityTheory.covariance_self
    (continuous_spinObservable v).aemeasurable]
  have hvariance := ProbabilityTheory.variance_le_expectation_sq
    (μ := law σ θ) (continuous_spinObservable v).aestronglyMeasurable
  calc
    ProbabilityTheory.variance (spinObservable v) (law σ θ)
        ≤ (law σ θ)[fun s => (spinObservable v s) ^ 2] := hvariance
    _ ≤ ∫ s, ‖v‖ ^ 2 ∂(law σ θ) := by
          change (∫ s, (spinObservable v s) ^ 2 ∂(law σ θ)) ≤
            ∫ s, ‖v‖ ^ 2 ∂(law σ θ)
          apply integral_mono
          · exact (spinObservable_memLp_two (law σ θ) v).integrable_sq
          · exact integrable_const _
          · intro s
            have habs := abs_spinObservable_le_norm v s
            change (spinObservable v s) ^ 2 ≤ ‖v‖ ^ 2
            calc (spinObservable v s) ^ 2 = |spinObservable v s| ^ 2 := (sq_abs _).symm
              _ ≤ ‖v‖ ^ 2 := by gcongr
    _ = ‖v‖ ^ 2 := by simp

/-- Cauchy--Schwarz bound for the spherical covariance form. Positivity and the
diagonal estimate control its mixed terms by applying them to normalized sums
and differences. -/
theorem covarianceHessian_abs_le_norm_mul (θ u v : E) :
    |covarianceHessian σ θ u v| ≤ ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst u
    simp [covarianceHessian]
  by_cases hv : v = 0
  · subst v
    simp [covarianceHessian]
  let a : ℝ := ‖u‖
  let b : ℝ := ‖v‖
  let x : E := a⁻¹ • u
  let y : E := b⁻¹ • v
  have ha : 0 < a := by simp [a, norm_pos_iff.mpr hu]
  have hb : 0 < b := by simp [b, norm_pos_iff.mpr hv]
  have hx : ‖x‖ = 1 := by
    dsimp [x]
    calc
      ‖a⁻¹ • u‖ = |a⁻¹| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = a⁻¹ * a := by rw [abs_of_pos (inv_pos.mpr ha)]
      _ = 1 := inv_mul_cancel₀ ha.ne'
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    calc
      ‖b⁻¹ • v‖ = |b⁻¹| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = b⁻¹ * b := by rw [abs_of_pos (inv_pos.mpr hb)]
      _ = 1 := inv_mul_cancel₀ hb.ne'
  have hxx : covarianceHessian σ θ x x ≤ 1 := by
    have h := covarianceHessian_le_norm_sq σ θ x
    simpa [hx] using h
  have hyy : covarianceHessian σ θ y y ≤ 1 := by
    have h := covarianceHessian_le_norm_sq σ θ y
    simpa [hy] using h
  have hplusExpand :
      covarianceHessian σ θ (x + y) (x + y) =
        covarianceHessian σ θ x x + 2 * covarianceHessian σ θ x y +
          covarianceHessian σ θ y y := by
    rw [covarianceHessian_add_left, covarianceHessian_add_right,
      covarianceHessian_add_right, covarianceHessian_symm σ θ y x]
    ring
  have hminusExpand :
      covarianceHessian σ θ (x - y) (x - y) =
        covarianceHessian σ θ x x - 2 * covarianceHessian σ θ x y +
          covarianceHessian σ θ y y := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ y, covarianceHessian_add_left,
      covarianceHessian_add_right, covarianceHessian_add_right,
      covarianceHessian_smul_right σ θ (-1 : ℝ) x y,
      covarianceHessian_smul_left σ θ (-1 : ℝ) y x,
      covarianceHessian_smul_left σ θ (-1 : ℝ) y ((-1 : ℝ) • y),
      covarianceHessian_smul_right σ θ (-1 : ℝ) y y,
      covarianceHessian_symm σ θ y x]
    ring
  have hplus := covarianceHessian_nonneg σ θ (x + y)
  rw [hplusExpand] at hplus
  have hminus := covarianceHessian_nonneg σ θ (x - y)
  rw [hminusExpand] at hminus
  have hc : |covarianceHessian σ θ x y| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [hplus, hminus, hxx, hyy]
  have hscale : covarianceHessian σ θ u v =
      (a * b) * covarianceHessian σ θ x y := by
    dsimp [x, y]
    rw [covarianceHessian_smul_left, covarianceHessian_smul_right]
    field_simp [ha.ne', hb.ne']
  calc
    |covarianceHessian σ θ u v| = |(a * b) * covarianceHessian σ θ x y| := by rw [hscale]
    _ = (a * b) * |covarianceHessian σ θ x y| := by
          rw [abs_mul, abs_of_pos (mul_pos ha hb)]
    _ ≤ a * b := by
          calc
            (a * b) * |covarianceHessian σ θ x y| ≤ (a * b) * 1 :=
              mul_le_mul_of_nonneg_left hc (le_of_lt (mul_pos ha hb))
            _ = a * b := mul_one _

/-- Second directional derivative of the log partition equals the covariance Hessian. -/
theorem iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian
    (θ v : E) :
    iteratedDeriv 2 (directionalPotential σ θ v) 0 =
      covarianceHessian σ θ v v := by
  have hfun : directionalPotential σ θ v =
      ProbabilityTheory.cgf (spinObservable v) (law σ θ) := by
    funext t
    exact directionalPotential_eq_cgf σ θ v t
  rw [hfun]
  have h0 : 0 ∈ interior
      (ProbabilityTheory.integrableExpSet (spinObservable v) (law σ θ)) :=
    mem_interior_integrableExpSet_spinObservable (law σ θ) v 0
  have hvar := ProbabilityTheory.variance_tilted_mul
    (μ := law σ θ) (X := spinObservable v) (t := 0) h0
  calc
    iteratedDeriv 2 (ProbabilityTheory.cgf (spinObservable v) (law σ θ)) 0 =
        ProbabilityTheory.variance (spinObservable v) (law σ θ) := by
          simpa using hvar.symm
    _ = covarianceHessian σ θ v v := by
      rw [covarianceHessian, ProbabilityTheory.covariance_self
        (continuous_spinObservable v).aemeasurable]

/-- Polarization recovers the mixed covariance Hessian from second directional derivatives. -/
theorem two_mul_covarianceHessian_eq_polarized_second_derivative
    (θ u v : E) :
    2 * covarianceHessian σ θ u v =
      iteratedDeriv 2 (directionalPotential σ θ (u + v)) 0 -
      iteratedDeriv 2 (directionalPotential σ θ u) 0 -
      iteratedDeriv 2 (directionalPotential σ θ v) 0 := by
  rw [iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian,
    iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian,
    iteratedDeriv_two_directionalPotential_zero_eq_covarianceHessian,
    covarianceHessian_add_left, covarianceHessian_add_right, covarianceHessian_add_right,
    covarianceHessian_symm σ θ v u]
  ring

end ExponentialFamily

section VonMisesFisher

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The normalized Haar-induced probability measure on the unit sphere. -/
noncomputable def vmfBaseMeasure : Measure (UnitSphere E) :=
  sphereHaarProbability μ

instance instIsProbabilityMeasureVMFBase : IsProbabilityMeasure (vmfBaseMeasure μ) := by
  unfold vmfBaseMeasure
  infer_instance

/-- vMF partition function in the natural parameter `θ = β h`. -/
noncomputable def vmfPartition (β : ℝ) (h : E) : ℝ :=
  partition (vmfBaseMeasure μ) (β • h)

/-- vMF log-partition potential. -/
noncomputable def vmfLogPartition (β : ℝ) (h : E) : ℝ :=
  logPartition (vmfBaseMeasure μ) (β • h)

/-- The von Mises--Fisher probability law on the Haar-normalized unit sphere. -/
noncomputable def vmfLaw (β : ℝ) (h : E) : Measure (UnitSphere E) :=
  law (vmfBaseMeasure μ) (β • h)

instance instIsProbabilityMeasureVMFLaw (β : ℝ) (h : E) :
    IsProbabilityMeasure (vmfLaw μ β h) := by
  unfold vmfLaw
  infer_instance

/-- vMF mean spin response. -/
noncomputable def vmfResponse (β : ℝ) (h : E) : E :=
  response (vmfBaseMeasure μ) (β • h)

/-- The vMF response remains in the closed unit ball. -/
theorem norm_vmfResponse_le_one (β : ℝ) (h : E) :
    ‖vmfResponse μ β h‖ ≤ 1 := by
  exact norm_response_le_one (vmfBaseMeasure μ) (β • h)

/-- The vMF covariance Hessian as a native bilinear form. -/
noncomputable def vmfCovarianceHessian (β : ℝ) (h : E) : LinearMap.BilinForm ℝ E :=
  covarianceHessianBilin (vmfBaseMeasure μ) (β • h)

/-- Positive semidefiniteness of the vMF covariance Hessian. -/
theorem vmfCovarianceHessian_nonneg (β : ℝ) (h v : E) :
    0 ≤ vmfCovarianceHessian μ β h v v := by
  exact covarianceHessian_nonneg (vmfBaseMeasure μ) (β • h) v

end VonMisesFisher

end
end InfoGeometry.LLM.SphericalVMF
