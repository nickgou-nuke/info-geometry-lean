/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.RealOperatorGapCentering
import InfoGeometry.OperatorAlgebra.IsometricCompression
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Rayleigh energy, squared energy, and isometric compression

The mean energy and the square root of the mean squared energy are different
variational functionals. On an arbitrary nonzero real Hilbert vector, their
precise discrepancy is the normalized squared norm of the eigenvector residual.
For a symmetric bounded operator, root mean squared energy equals the absolute
mean exactly on an eigenvector; equality with the mean also needs a nonnegative
mean. No normalization, diagonalization, or eigenbasis is assumed.

The compression results reuse `OperatorAlgebra.IsometricCompression.compress`.
A lower bound is transported from an explicit quadratic-form bound on the
isometry's range. An isometry or a projection does not supply that bound by
itself. The isometry need not be surjective, so it is not called a whole-space
unitary. These are bounded-operator foundations: no unbounded Dirac domains,
many-body stability, gravitational interpretation, or nuclear prediction is
asserted.
-/

noncomputable section

namespace InfoGeometry.Physics.FMDVariationalEnergy

open scoped InnerProductSpace
open InfoGeometry.OperatorAlgebra.IsometricCompression
open InfoGeometry.Analysis.RealOperatorGapCentering

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The native Rayleigh quotient of the Hamiltonian. -/
def meanEnergy (H : E →L[ℝ] E) (ψ : E) : ℝ :=
  H.rayleighQuotient ψ

/-- The native Rayleigh quotient of the actual squared operator. -/
def secondEnergyMoment (H : E →L[ℝ] E) (ψ : E) : ℝ :=
  (H.comp H).rayleighQuotient ψ

/-- The normalized squared norm of the residual of the Rayleigh eigenvalue. -/
def energyVariance (H : E →L[ℝ] E) (ψ : E) : ℝ :=
  ‖H ψ - meanEnergy H ψ • ψ‖ ^ 2 / ‖ψ‖ ^ 2

/-- Root mean squared energy, with Mathlib's real square root. -/
def rmsEnergy (H : E →L[ℝ] E) (ψ : E) : ℝ :=
  Real.sqrt (secondEnergyMoment H ψ)

theorem meanEnergy_eq_inner_div (H : E →L[ℝ] E) (ψ : E) :
    meanEnergy H ψ = ⟪ψ, H ψ⟫_ℝ / ‖ψ‖ ^ 2 := by
  simp only [meanEnergy, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
    real_inner_comm (H ψ) ψ]

/-- The second moment is an actual squared operator norm on the state. -/
theorem secondEnergyMoment_eq_norm_div
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) :
    secondEnergyMoment H ψ = ‖H ψ‖ ^ 2 / ‖ψ‖ ^ 2 := by
  change meanEnergy (H.comp H) ψ = _
  rw [meanEnergy_eq_inner_div]
  have hsecond : ⟪ψ, (H.comp H) ψ⟫_ℝ = ‖H ψ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (hH ψ (H ψ)).symm
  rw [hsecond]

theorem secondEnergyMoment_nonneg
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) :
    0 ≤ secondEnergyMoment H ψ := by
  rw [secondEnergyMoment_eq_norm_div H hH ψ]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

theorem energyVariance_nonneg (H : E →L[ℝ] E) (ψ : E) :
    0 ≤ energyVariance H ψ :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Orthogonal residual expansion for an unnormalized real state. -/
theorem energy_residual_norm_sq (H : E →L[ℝ] E) (ψ : E) (hψ : ψ ≠ 0) :
    ‖H ψ - meanEnergy H ψ • ψ‖ ^ 2 =
      ‖H ψ‖ ^ 2 - (meanEnergy H ψ) ^ 2 * ‖ψ‖ ^ 2 := by
  have hn : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  have hm : meanEnergy H ψ * ‖ψ‖ ^ 2 = ⟪ψ, H ψ⟫_ℝ := by
    rw [meanEnergy_eq_inner_div]
    exact div_mul_cancel₀ _ hn
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (H ψ) ψ]
  have hm2 := congrArg (fun t : ℝ => meanEnergy H ψ * t) hm
  rw [real_inner_comm] at hm2
  have hnorm : ‖meanEnergy H ψ • ψ‖ ^ 2 =
      (meanEnergy H ψ) ^ 2 * ‖ψ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith [hm2, hnorm]

/-- Actual second moment minus squared mean equals the normalized residual.
This generalizes the unit-state identity to the native Rayleigh quotient. -/
theorem energyVariance_eq_second_sub_mean_sq
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) (hψ : ψ ≠ 0) :
    energyVariance H ψ = secondEnergyMoment H ψ - (meanEnergy H ψ) ^ 2 := by
  have hn : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  rw [energyVariance, energy_residual_norm_sq H ψ hψ,
    secondEnergyMoment_eq_norm_div H hH ψ]
  field_simp [hn]

/-- Vanishing variance is exactly the eigenvector equation at the Rayleigh value. -/
theorem energyVariance_eq_zero_iff
    (H : E →L[ℝ] E) (ψ : E) (hψ : ψ ≠ 0) :
    energyVariance H ψ = 0 ↔ H ψ = meanEnergy H ψ • ψ := by
  have hn : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hψ)
  constructor
  · intro h
    have hs : ‖H ψ - meanEnergy H ψ • ψ‖ ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp h).resolve_right hn
    have hz : ‖H ψ - meanEnergy H ψ • ψ‖ = 0 := by
      nlinarith [norm_nonneg (H ψ - meanEnergy H ψ • ψ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  · intro h
    have hres : H ψ - meanEnergy H ψ • ψ = 0 := sub_eq_zero.mpr h
    simp [energyVariance, hres]

/-- Root mean squared energy always dominates the absolute mean. -/
theorem abs_meanEnergy_le_rmsEnergy
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) (hψ : ψ ≠ 0) :
    |meanEnergy H ψ| ≤ rmsEnergy H ψ := by
  have hv := energyVariance_nonneg H ψ
  rw [energyVariance_eq_second_sub_mean_sq H hH ψ hψ] at hv
  exact Real.abs_le_sqrt (by linarith)

/-- Equality of RMS and absolute mean characterizes genuine eigenvectors. -/
theorem rmsEnergy_eq_abs_meanEnergy_iff
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) (hψ : ψ ≠ 0) :
    rmsEnergy H ψ = |meanEnergy H ψ| ↔ H ψ = meanEnergy H ψ • ψ := by
  constructor
  · intro h
    have hs : secondEnergyMoment H ψ = (meanEnergy H ψ) ^ 2 := by
      have hsq := congrArg (fun x : ℝ => x ^ 2) h
      simpa only [rmsEnergy, Real.sq_sqrt (secondEnergyMoment_nonneg H hH ψ),
        sq_abs] using hsq
    apply (energyVariance_eq_zero_iff H ψ hψ).mp
    rw [energyVariance_eq_second_sub_mean_sq H hH ψ hψ, hs, sub_self]
  · intro h
    have hv := (energyVariance_eq_zero_iff H ψ hψ).mpr h
    rw [energyVariance_eq_second_sub_mean_sq H hH ψ hψ] at hv
    rw [rmsEnergy, sub_eq_zero.mp hv, Real.sqrt_sq_eq_abs]

/-- Replacing RMS by the mean is valid only on an eigenvector with nonnegative mean. -/
theorem rmsEnergy_eq_meanEnergy_iff
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) (hψ : ψ ≠ 0)
    (hmean : 0 ≤ meanEnergy H ψ) :
    rmsEnergy H ψ = meanEnergy H ψ ↔ H ψ = meanEnergy H ψ • ψ := by
  simpa only [abs_of_nonneg hmean] using rmsEnergy_eq_abs_meanEnergy_iff H hH ψ hψ

/-- Away from an eigenvector, the two nonnegative energy functionals differ strictly. -/
theorem meanEnergy_lt_rmsEnergy_of_not_eigenvector
    (H : E →L[ℝ] E) (hH : H.IsSymmetric) (ψ : E) (hψ : ψ ≠ 0)
    (hmean : 0 ≤ meanEnergy H ψ)
    (hne : H ψ ≠ meanEnergy H ψ • ψ) :
    meanEnergy H ψ < rmsEnergy H ψ := by
  have hle : meanEnergy H ψ ≤ rmsEnergy H ψ := by
    simpa only [abs_of_nonneg hmean] using abs_meanEnergy_le_rmsEnergy H hH ψ hψ
  have hnot : rmsEnergy H ψ ≠ meanEnergy H ψ := by
    intro heq
    exact hne ((rmsEnergy_eq_meanEnergy_iff H hH ψ hψ hmean).mp heq)
  exact lt_of_le_of_ne hle (Ne.symm hnot)

/-- A stated quadratic-form lower bound gives the corresponding Rayleigh bound. -/
theorem meanEnergy_lower_bound
    (H : E →L[ℝ] E) (a : ℝ)
    (hlo : ∀ x : E, a * ‖x‖ ^ 2 ≤ ⟪x, H x⟫_ℝ)
    (ψ : E) (hψ : ψ ≠ 0) : a ≤ meanEnergy H ψ := by
  rw [meanEnergy_eq_inner_div]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hψ) 2)).mpr (hlo ψ)

section Compression

variable [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The actual compressed energy pairing is the ambient pairing on the embedded states. -/
theorem inner_compress (V : E →ₗᵢ[ℝ] F) (H : F →L[ℝ] F) (x y : E) :
    ⟪x, compress V H y⟫_ℝ = ⟪V x, H (V y)⟫_ℝ := by
  change ⟪x, V.toContinuousLinearMap.adjoint (H (V y))⟫_ℝ = _
  exact V.toContinuousLinearMap.adjoint_inner_right x (H (V y))

/-- A symmetric ambient Hamiltonian has a symmetric compression. -/
theorem compress_isSymmetric (V : E →ₗᵢ[ℝ] F) (H : F →L[ℝ] F)
    (hH : H.IsSymmetric) : (compress V H).IsSymmetric := by
  have hs : IsSelfAdjoint H := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hH
  have hc : IsSelfAdjoint (compress V H) := by
    change star (compress V H) = compress V H
    rw [← compress_star, hs.star_eq]
  exact hc.isSymmetric

/-- A range-form lower bound transports to the compressed native operator order.
The lower bound is an explicit hypothesis, not a consequence of projection. -/
theorem lower_bound_compress_of_range
    (V : E →ₗᵢ[ℝ] F) (H : F →L[ℝ] F) (hH : H.IsSymmetric) (a : ℝ)
    (hlo : ∀ x : E, a * ‖V x‖ ^ 2 ≤ ⟪V x, H (V x)⟫_ℝ) :
    a • (1 : E →L[ℝ] E) ≤ compress V H := by
  apply (scalar_le_iff_quadratic _ (compress_isSymmetric V H hH) a).mpr
  intro x
  rw [inner_compress]
  simpa only [V.norm_map] using hlo x

/-- An ambient lower Loewner bound is retained by an arbitrary isometric compression. -/
theorem lower_bound_compress
    (V : E →ₗᵢ[ℝ] F) (H : F →L[ℝ] F) (hH : H.IsSymmetric) (a : ℝ)
    (hlo : a • (1 : F →L[ℝ] F) ≤ H) :
    a • (1 : E →L[ℝ] E) ≤ compress V H := by
  exact lower_bound_compress_of_range V H hH a
    (fun x => (scalar_le_iff_quadratic H hH a).mp hlo (V x))

/-- Rayleigh energy is preserved by the actual isometric compression. -/
theorem meanEnergy_compress (V : E →ₗᵢ[ℝ] F) (H : F →L[ℝ] F) (ψ : E) :
    meanEnergy (compress V H) ψ = meanEnergy H (V ψ) := by
  rw [meanEnergy_eq_inner_div, meanEnergy_eq_inner_div, inner_compress, V.norm_map]

/-- Stability of compressed trial-state energies requires a bound on the retained range. -/
theorem meanEnergy_compress_lower_bound_of_range
    (V : E →ₗᵢ[ℝ] F) (H : F →L[ℝ] F) (a : ℝ)
    (hlo : ∀ x : E, a * ‖V x‖ ^ 2 ≤ ⟪V x, H (V x)⟫_ℝ)
    (ψ : E) (hψ : ψ ≠ 0) :
    a ≤ meanEnergy (compress V H) ψ := by
  apply meanEnergy_lower_bound
  · intro x
    rw [inner_compress]
    simpa only [V.norm_map] using hlo x
  · exact hψ

end Compression

end InfoGeometry.Physics.FMDVariationalEnergy
