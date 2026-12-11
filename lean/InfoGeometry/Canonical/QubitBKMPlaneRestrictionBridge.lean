/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.AnisotropicBKMHessianAndMultiQubitSpohn
import InfoGeometry.QuantumGeometry.QubitPetzRadialMetric

set_option autoImplicit false

/-!
# Spectral qubit BKM metric as a Bloch-ball plane restriction

This bridge identifies the existing spectral radial/tangential qubit BKM
formula with the restriction of the existing three-dimensional Bloch-ball
BKM quadratic form to the `x-z` plane. It proves equality on that embedded
plane; it does not assert a global isomorphism between the spectral owner and
the full Bloch ball.
-/

namespace InfoGeometry.Canonical.QubitBKMPlaneRestrictionBridge

open InfoGeometry.QuantumGeometry.QubitPetzRadialMetric
open InfoGeometry.Modular.AnisotropicBKMHessianAndMultiQubitSpohn
open InfoGeometry.Modular.WeldedBlochQuantumSpohnSynthesis
open InfoGeometry.Modular.GKSLGibbsAndDuallyFlatSpinCumulants
open InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics

/-- Embed the diagonal qubit state of radius `r` as the positive `z` Bloch
vector in the repository's `ℝ³` carrier. -/
def qubitZBlochPoint (r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, r]

/-- Embed the qubit radial/tangential variation in the `x-z` plane of `ℝ³`. -/
def qubitXZBlochTangent (dx dz : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dx, 0, dz]

private theorem qubitZBlochPoint_norm {r : ℝ} (hr : 0 < r) :
    ‖qubitZBlochPoint r‖ = r := by
  rw [qubitZBlochPoint, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  simp [Real.sqrt_sq_eq_abs, abs_of_pos hr]

private theorem qubitXZBlochTangent_norm_sq (dx dz : ℝ) :
    ‖qubitXZBlochTangent dx dz‖ ^ 2 = dx ^ 2 + dz ^ 2 := by
  rw [qubitXZBlochTangent, PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three]

private theorem qubitZ_point_inner_XZ_tangent (r dx dz : ℝ) :
    inner ℝ (qubitZBlochPoint r) (qubitXZBlochTangent dx dz) = r * dz := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [qubitZBlochPoint, qubitXZBlochTangent, dotProduct,
    PiLp.toLp_apply, Fin.sum_univ_three]
  ring

/-- The `z`-axis Bloch point is the same concrete `2 × 2` matrix as the
diagonal spectral qubit state owned by the Petz metric development. -/
theorem blochDensity3_qubitZ_eq_spectral
    (r : ℝ) (hr : |r| < 1) :
    blochDensity3 (qubitZBlochPoint r) =
      diagDensityMatrix (spectralQubitState r hr) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochDensity3, blochState, qubitZBlochPoint,
      spectralQubitState, diagDensityMatrix]

/-- The affine Bloch matrix map sends the embedded `x-z` line to the
spectral qubit variation `blochVariation dx dz`. -/
theorem blochState_qubitXZ_affine
    (r dx dz s : ℝ) :
    blochState (qubitZBlochPoint r + s • qubitXZBlochTangent dx dz) =
      blochState (qubitZBlochPoint r) + s • blochVariation dx dz := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blochState, blochVariation, qubitZBlochPoint,
      qubitXZBlochTangent] <;> ring

/-- On the embedded `x-z` plane, the full `ℝ³` Bloch BKM quadratic form
equals the spectral qubit BKM metric. The radial coefficient is classical
and the transverse coefficient is the same `artanh(r)/r` term in both owners.
-/
theorem bkmMetric3_restrict_xz_plane
    (r dx dz : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    bkmMetric3 (qubitZBlochPoint r) (qubitXZBlochTangent dx dz) =
      bkmTangentMetric
        (spectralQubitState r (by rw [abs_of_pos hr]; exact hr1))
        (blochVariation dx dz) := by
  rw [bkm_qubit_bloch_formula r dx dz hr hr1]
  unfold bkmMetric3
  rw [qubitZBlochPoint_norm hr,
    qubitXZBlochTangent_norm_sq dx dz,
    qubitZ_point_inner_XZ_tangent r dx dz]
  dsimp [bkmMetric3, bkmRadialDiff]
  simp only [hr.ne', ↓reduceIte]
  have hrIcc : r ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor <;> linarith
  have hcanonical : canonicalTheta r = Real.artanh r := by
    dsimp [canonicalTheta]
    rw [Real.artanh_eq_half_log hrIcc]
  have hratio : artanhRatio r = Real.artanh r / r := by
    dsimp [artanhRatio]
    rw [if_neg hr.ne', hcanonical]
  rw [hratio]
  have hden : 1 - r ^ 2 ≠ 0 := by nlinarith
  field_simp [hr.ne', hden]
  ring

end InfoGeometry.Canonical.QubitBKMPlaneRestrictionBridge
