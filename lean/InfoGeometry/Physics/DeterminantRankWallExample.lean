/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DeterminantBerezinianLineBundle
import InfoGeometry.Physics.SpectralJetRankWallExample

/-!
# Determinant Rank-Wall Example

Explicit 5×5 Jordan–Drazin rank-wall witness showing positive BKM determinant away from
the wall, vanishing on the wall, and nonzero reduced length-one determinant.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.DeterminantRankWallExample
open Matrix
open InfoGeometry.Canonical.DeterminantBerezinianLineBundle
open InfoGeometry.Physics.SpectralJetRankWallExample
open KuboMoriBogoliubov

/-- Every faithful BKM metric sees the same wall, independently of
the positive eigenvalue profile. -/
theorem faithful_volume_wall (rho : FaithfulDensityState (Fin 5)) (t : ℝ) :
    bkmDeterminantMetric rho (W t) N 3=0 ↔ t=0 := by
  constructor
  · intro h
    by_contra ht
    have he := exact_away t ht
    exact cyclic_metric_ne_zero rho _ _ 3 ⟨he.1, he.2⟩ h
  · rintro rfl
    apply cyclic_metric_zero_of_last rho _ _ 2
    rw [W_mul_N_sq, zero_smul]

theorem faithful_volume_away (rho : FaithfulDensityState (Fin 5))
    (t : ℝ) (ht : t≠0) : 0 < bkmDeterminantMetric rho (W t) N 3 := by
  have he := exact_away t ht
  exact cyclic_metric_pos rho (W t) N 3
    (⟨he.1, he.2⟩ :
      InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.ExactOrder (W t) N 3)

theorem faithful_reduced_volume (rho : FaithfulDensityState (Fin 5)) :
    0 < bkmDeterminantMetric rho (W 0) N 1 :=
  cyclic_metric_pos rho (W 0) N 1
    (⟨exact_at_zero.1, exact_at_zero.2⟩ :
      InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil.ExactOrder (W 0) N 1)

/-- The wall multiplicity is not the rank jump. In the fixed ambient
three-coordinate trivialization the frame coefficient matrix is this
triangular matrix of columns. -/
def frameCoordinates (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t,0,0; 0,t,0; 1,0,t]

theorem frame_det (t : ℝ) : (frameCoordinates t).det=t^3 := by
  rw [Matrix.det_fin_three]
  simp [frameCoordinates]
  ring

theorem frame_gram_det (t : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    ((frameCoordinates t)ᵀ*G*frameCoordinates t).det = t^6*G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, frame_det]
  ring

theorem frameCoordinates_noncomm_diag :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨frameCoordinates 1, Matrix.diagonal ![1, 2, 3], ?_⟩
  intro h
  have h20 := congr_fun (congr_fun h 2) 0
  simp [frameCoordinates, Matrix.mul_apply, Fin.sum_univ_three] at h20

end InfoGeometry.Physics.DeterminantRankWallExample
