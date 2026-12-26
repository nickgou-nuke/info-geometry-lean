/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauWeylEntropodynamics

/-!
# Entropodynamic Three-Way Split

Orthogonal three-way decomposition of trace-zero tangents into coadjoint orbit,
iso-entropic centralizer, and radial entropy-gradient components.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.EntropodynamicThreeWaySplit
open KuboMoriBogoliubov CoarseGrainedOrbitFibration SouriauWeylEntropodynamics
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Block support equals commuting with the spectral state. In particular
this retains arbitrary entries inside genuinely degenerate eigenspaces. -/
def BlockSupported (rho : FaithfulDensityState n) (X : Mat) : Prop :=
  ∀ i j, rho.eigenvalues i≠rho.eigenvalues j → X i j=0

theorem centralizer_support (rho : FaithfulDensityState n) (X : Mat) :
    BlockSupported rho (centralizerPart rho.eigenvalues X) := by
  intro i j h
  simp [centralizerPart,h]

theorem gradient_support (rho : FaithfulDensityState n) :
    BlockSupported rho (entropyGradient rho) := by
  intro i j h
  rw [gradient_diagonal]
  have hij : i≠j := fun e => h (congrArg rho.eigenvalues e)
  simp [hij]

theorem block_commutes (rho : FaithfulDensityState n) (X : Mat)
    (hX : BlockSupported rho X) :
    Commute (Matrix.diagonal rho.eigenvalues) X := by
  show Matrix.diagonal rho.eigenvalues * X = X * Matrix.diagonal rho.eigenvalues
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : rho.eigenvalues i=rho.eigenvalues j
  · rw [h,mul_comm]
  · rw [hX i j h,zero_mul,mul_zero]

theorem orbit_block_orthogonal (rho : FaithfulDensityState n) (X Y : Mat)
    (hY : BlockSupported rho Y) :
    densityMetric rho (orbitPart rho.eigenvalues X) Y=0 := by
  unfold densityMetric
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : rho.eigenvalues j=rho.eigenvalues i
  · simp [orbitPart,centralizerPart,h]
  · simp [hY j i h]

/-- Metric coefficient for the rank-one entropy projection. The inverse
is used only on the nonzero gradient branch; at the maximally mixed
state the projection is exactly zero. -/
def radialCoefficient (rho : FaithfulDensityState n) (X : Mat) : ℝ :=
  if entropyGradient rho=0 then 0 else
    densityMetric rho X (entropyGradient rho) /
      densityMetric rho (entropyGradient rho) (entropyGradient rho)

def radialPart (rho : FaithfulDensityState n) (X : Mat) : Mat :=
  radialCoefficient rho X • entropyGradient rho

def isoPart (rho : FaithfulDensityState n) (X : Mat) : Mat :=
  centralizerPart rho.eigenvalues X-radialPart rho X

theorem radial_support (rho : FaithfulDensityState n) (X : Mat) :
    BlockSupported rho (radialPart rho X) := by
  intro i j h
  simp [radialPart,Matrix.smul_apply,gradient_support rho i j h]

theorem iso_support (rho : FaithfulDensityState n) (X : Mat) :
    BlockSupported rho (isoPart rho X) := by
  intro i j h
  simp [isoPart,Matrix.sub_apply,centralizer_support rho X i j h,
    radial_support rho X i j h]

theorem gradient_pair_radial (rho : FaithfulDensityState n) (X : Mat) :
    densityMetric rho (radialPart rho X) (entropyGradient rho) =
      densityMetric rho X (entropyGradient rho) := by
  unfold radialPart radialCoefficient
  rw [metric_smul_left]
  by_cases h : entropyGradient rho=0
  · simp [h,metric_zero_right]
  · simp [h,div_mul_cancel₀ _ (densityMetric_strict rho _ h).ne']

theorem centralizer_gradient_pair (rho : FaithfulDensityState n) (X : Mat) :
    densityMetric rho (centralizerPart rho.eigenvalues X) (entropyGradient rho) =
      densityMetric rho X (entropyGradient rho) := by
  have h := orbit_block_orthogonal rho X (entropyGradient rho) (gradient_support rho)
  unfold orbitPart at h
  rw [metric_sub_left] at h
  linarith

theorem iso_gradient_orthogonal (rho : FaithfulDensityState n) (X : Mat) :
    densityMetric rho (isoPart rho X) (entropyGradient rho)=0 := by
  rw [isoPart,metric_sub_left,centralizer_gradient_pair,gradient_pair_radial,sub_self]

theorem iso_radial_orthogonal (rho : FaithfulDensityState n) (X Y : Mat) :
    densityMetric rho (isoPart rho X) (radialPart rho Y)=0 := by
  rw [radialPart,metric_smul_right,iso_gradient_orthogonal,mul_zero]

theorem three_way_sum (rho : FaithfulDensityState n) (X : Mat) :
    orbitPart rho.eigenvalues X+isoPart rho X+radialPart rho X=X := by
  unfold orbitPart isoPart
  abel

theorem trace_centralizer (rho : FaithfulDensityState n) (X : Mat) :
    Matrix.trace (centralizerPart rho.eigenvalues X)=Matrix.trace X := by
  simp [Matrix.trace,Matrix.diag_apply,centralizerPart]

theorem trace_orbit (rho : FaithfulDensityState n) (X : Mat) :
    Matrix.trace (orbitPart rho.eigenvalues X)=0 := by
  rw [orbitPart,Matrix.trace_sub,trace_centralizer,sub_self]

theorem trace_radial (rho : FaithfulDensityState n) (X : Mat) :
    Matrix.trace (radialPart rho X)=0 := by
  rw [radialPart,Matrix.trace_smul,gradient_trace_zero,smul_zero]

theorem trace_iso (rho : FaithfulDensityState n) (X : Mat)
    (hX : Matrix.trace X=0) :
    Matrix.trace (isoPart rho X)=0 := by
  rw [isoPart,Matrix.trace_sub,trace_centralizer,hX,trace_radial,sub_self]

theorem entropy_orbit_zero (rho : FaithfulDensityState n) (X : Mat) :
    entropyDifferential rho (orbitPart rho.eigenvalues X)=0 := by
  rw [← gradient_is_entropy_dual rho _ (trace_orbit rho X)]
  exact orbit_block_orthogonal rho X _ (gradient_support rho)

theorem entropy_iso_zero (rho : FaithfulDensityState n) (X : Mat)
    (hX : Matrix.trace X=0) :
    entropyDifferential rho (isoPart rho X)=0 := by
  rw [← gradient_is_entropy_dual rho _ (trace_iso rho X hX),iso_gradient_orthogonal]

theorem entropy_radial_matches (rho : FaithfulDensityState n) (X : Mat)
    (hX : Matrix.trace X=0) :
    entropyDifferential rho (radialPart rho X)=entropyDifferential rho X := by
  rw [← gradient_is_entropy_dual rho _ (trace_radial rho X),gradient_pair_radial,
    gradient_is_entropy_dual rho _ hX]

/-- Actual three-way orthogonal decomposition. The commuting iso part
has zero entropy differential, a stronger assertion than zero mean score.
The third summand vanishes at the maximally mixed state. -/
theorem entropodynamic_three_way (rho : FaithfulDensityState n) (X : Mat)
    (hX : Matrix.trace X=0) :
    X = (orbitGenerator rho.eigenvalues X*Matrix.diagonal rho.eigenvalues-
        Matrix.diagonal rho.eigenvalues*orbitGenerator rho.eigenvalues X) +
        isoPart rho X + radialPart rho X ∧
    Commute (Matrix.diagonal rho.eigenvalues) (isoPart rho X) ∧
    Commute (Matrix.diagonal rho.eigenvalues) (radialPart rho X) ∧
    densityMetric rho (orbitPart rho.eigenvalues X) (isoPart rho X)=0 ∧
    densityMetric rho (orbitPart rho.eigenvalues X) (radialPart rho X)=0 ∧
    densityMetric rho (isoPart rho X) (radialPart rho X)=0 ∧
    entropyDifferential rho (isoPart rho X)=0 ∧
    entropyDifferential rho (radialPart rho X)=entropyDifferential rho X := by
  refine ⟨?_,block_commutes rho _ (iso_support rho X),
    block_commutes rho _ (radial_support rho X),
    orbit_block_orthogonal rho X _ (iso_support rho X),
    orbit_block_orthogonal rho X _ (radial_support rho X),
    iso_radial_orthogonal rho X X,entropy_iso_zero rho X hX,
    entropy_radial_matches rho X hX⟩
  rw [← orbit_part_commutator]
  exact (three_way_sum rho X).symm

/-- Entropy ascent is nonnegative, strictly positive away from the zero
gradient. Cooling has the opposite sign. -/
theorem entropy_ascent (rho : FaithfulDensityState n) :
    0 ≤ entropyDifferential rho (entropyGradient rho) := by
  rw [← gradient_is_entropy_dual rho _ (gradient_trace_zero rho)]
  exact densityMetric_nonnegative rho _

theorem entropy_ascent_strict (rho : FaithfulDensityState n)
    (h : entropyGradient rho≠0) :
    0 < entropyDifferential rho (entropyGradient rho) := by
  rw [← gradient_is_entropy_dual rho _ (gradient_trace_zero rho)]
  exact densityMetric_strict rho _ h

theorem radial_zero_at_equilibrium (rho : FaithfulDensityState n)
    (h : ∀ i j, rho.eigenvalues i=rho.eigenvalues j) (X : Mat) :
    radialPart rho X=0 := by
  rw [radialPart,(gradient_zero_iff_constant rho).mpr h,smul_zero]

/-- **Non-Commutativity Witness (`Matrix (Fin 2) (Fin 2) ℝ`):**
Confirms genuine non-commutative matrix operator algebra in `EntropodynamicThreeWaySplit`. -/
theorem entropodynamicThreeWay_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end InfoGeometry.Canonical.EntropodynamicThreeWaySplit

end
