/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.MatrixCurvatureEnergy

/-! # The native curvature-energy Hessian with its curvature correction

The first derivative is differentiated as a continuous-linear-map-valued
function on the full finite matrix connection space. The resulting Hessian
contains both a positive square and the background-curvature term.
-/

noncomputable section

namespace InfoGeometry.Geometry.MatrixCurvatureEnergy

open scoped Matrix Matrix.Norms.L2Operator
open InfoGeometry.Analysis.MatrixTraceQuadratic

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ
local notation "Conn" => ι → Mat

/-- Continuous bilinear second differential of the actual curvature map. -/
def curvatureBilinear (i j : ι) : Conn →L[ℝ] Conn →L[ℝ] Mat :=
  ((ContinuousLinearMap.compL ℝ Conn Mat Mat).flip (ContinuousLinearMap.proj i)).comp
      ((ContinuousLinearMap.mul ℝ Mat).flip.comp (ContinuousLinearMap.proj j)) +
    ((ContinuousLinearMap.compL ℝ Conn Mat Mat).flip (ContinuousLinearMap.proj j)).comp
      ((ContinuousLinearMap.mul ℝ Mat).comp (ContinuousLinearMap.proj i)) -
    ((ContinuousLinearMap.compL ℝ Conn Mat Mat).flip (ContinuousLinearMap.proj j)).comp
      ((ContinuousLinearMap.mul ℝ Mat).flip.comp (ContinuousLinearMap.proj i)) -
    ((ContinuousLinearMap.compL ℝ Conn Mat Mat).flip (ContinuousLinearMap.proj i)).comp
      ((ContinuousLinearMap.mul ℝ Mat).comp (ContinuousLinearMap.proj j))

@[simp] theorem curvatureBilinear_apply (i j : ι) (B C : Conn) :
    curvatureBilinear i j B C =
      C i * B j + B i * C j - C j * B i - B j * C i := rfl

theorem curvatureBilinear_comm (i j : ι) (B C : Conn) :
    curvatureBilinear i j B C = curvatureBilinear i j C B := by
  simp only [curvatureBilinear_apply]
  noncomm_ring

theorem curvatureBilinear_self (i j : ι) (B : Conn) :
    curvatureBilinear i j B B = (2 : ℝ) • (B i * B j - B j * B i) := by
  simp only [curvatureBilinear_apply, two_smul]
  noncomm_ring

theorem hasFDerivAt_curvatureDifferential
    (D : ι → Mat →L[ℝ] Mat) (A : Conn) (i j : ι) :
    HasFDerivAt (fun B => curvatureDifferential D B i j) (curvatureBilinear i j) A := by
  let d₀ : Conn →L[ℝ] Mat := (D i).comp (ContinuousLinearMap.proj j) -
    (D j).comp (ContinuousLinearMap.proj i)
  have h := (curvatureBilinear (n := n) i j).hasFDerivAt (x := A) |>.const_add d₀
  convert! h using 1
  ext B C
  simp [d₀, curvatureDifferential, curvatureBilinear, ContinuousLinearMap.comp_apply]
  noncomm_ring

/-- The full continuous bilinear Hessian, obtained by the native chain rule. -/
def curvatureEnergyHessian (D : ι → Mat →L[ℝ] Mat) (A : Conn) :
    Conn →L[ℝ] Conn →L[ℝ] ℝ :=
  ∑ i, ∑ j,
    ((ContinuousLinearMap.compL ℝ Conn Mat ℝ).precompR Conn
      (tracePair (curvatureEntry D A i j)) (curvatureBilinear i j) +
    (ContinuousLinearMap.compL ℝ Conn Mat ℝ).precompL Conn
      (tracePair.comp (curvatureDifferential D A i j)) (curvatureDifferential D A i j))

theorem curvatureEnergyHessian_apply
    (D : ι → Mat →L[ℝ] Mat) (A B C : Conn) :
    curvatureEnergyHessian D A B C = ∑ i, ∑ j,
      (tracePair (curvatureDifferential D A i j B) (curvatureDifferential D A i j C) +
        tracePair (curvatureEntry D A i j) (curvatureBilinear i j B C)) := by
  simp only [curvatureEnergyHessian, sum_apply, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact add_comm _ _

private theorem curvatureDifferential_add
    (D : ι → Mat →L[ℝ] Mat) (A H B : Conn) (i j : ι) :
    curvatureDifferential D (A + H) i j B =
      curvatureDifferential D A i j B + curvatureBilinear i j H B := by
  simp only [curvatureDifferential_apply, curvatureBilinear_apply, Pi.add_apply,
    add_mul, mul_add]
  noncomm_ring

private noncomputable def curvatureEnergyHessianTermErr
    (D : ι → Mat →L[ℝ] Mat) (A : Conn) (i j : ι) (H : Conn) : Conn →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ Conn Mat ℝ)
      (tracePair (H i * H j - H j * H i)) (curvatureDifferential D A i j) +
    (ContinuousLinearMap.compL ℝ Conn Mat ℝ)
      (tracePair (curvatureDifferential D A i j H)) (curvatureBilinear i j H) +
    (ContinuousLinearMap.compL ℝ Conn Mat ℝ)
      (tracePair (H i * H j - H j * H i)) (curvatureBilinear i j H)

private theorem curvatureEnergyDifferential_sub_hessian_eq
    (D : ι → Mat →L[ℝ] Mat) (A H : Conn) :
    curvatureEnergyDifferential D (A + H) - curvatureEnergyDifferential D A -
        curvatureEnergyHessian D A H =
      ∑ i : ι, ∑ j : ι, curvatureEnergyHessianTermErr D A i j H := by
  ext B
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    curvatureEnergyDifferential_apply, curvatureEnergyHessian_apply,
    curvatureEnergyHessianTermErr, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hE : curvatureEntry D (A + H) i j =
      curvatureEntry D A i j + curvatureDifferential D A i j H +
        (H i * H j - H j * H i) := by
    have h1 := curvatureEntry_add_smul D A H i j 1
    simpa only [one_smul, one_pow] using h1
  have hD : curvatureDifferential D (A + H) i j B =
      curvatureDifferential D A i j B + curvatureBilinear i j H B :=
    curvatureDifferential_add D A H B i j
  rw [hE, hD]
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring

private theorem norm_commutator_le (H : Conn) (i j : ι) :
    ‖H i * H j - H j * H i‖ ≤ 2 * (‖H‖ * ‖H‖) := by
  have hHi : ‖H i‖ ≤ ‖H‖ := norm_le_pi_norm H i
  have hHj : ‖H j‖ ≤ ‖H‖ := norm_le_pi_norm H j
  calc
    ‖H i * H j - H j * H i‖ ≤ ‖H i * H j‖ + ‖H j * H i‖ := norm_sub_le _ _
    _ ≤ ‖H i‖ * ‖H j‖ + ‖H j‖ * ‖H i‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖H‖ * ‖H‖ + ‖H‖ * ‖H‖ :=
      add_le_add (mul_le_mul hHi hHj (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul hHj hHi (norm_nonneg _) (norm_nonneg _))
    _ = 2 * (‖H‖ * ‖H‖) := by ring

private theorem ht1_bound
    {D : ι → Mat →L[ℝ] Mat} {A : Conn} {i j : ι}
    {Ctp Cdiff : ℝ} (hCtp_pos : 0 ≤ Ctp)
    (hCtp : ∀ X Y : Mat, ‖tracePair X Y‖ ≤ Ctp * ‖X‖ * ‖Y‖)
    (hCdiff : ∀ H : Conn, ‖curvatureDifferential D A i j H‖ ≤ Cdiff * ‖H‖)
    (H B : Conn) :
    ‖tracePair (H i * H j - H j * H i) (curvatureDifferential D A i j B)‖ ≤
      (2 * Ctp * Cdiff) * (‖H‖ * ‖H‖) * ‖B‖ := by
  have h1 : Ctp * ‖H i * H j - H j * H i‖ ≤ Ctp * (2 * (‖H‖ * ‖H‖)) :=
    mul_le_mul_of_nonneg_left (norm_commutator_le H i j) hCtp_pos
  have h2 : Ctp * ‖H i * H j - H j * H i‖ * ‖curvatureDifferential D A i j B‖ ≤
      Ctp * (2 * (‖H‖ * ‖H‖)) * (Cdiff * ‖B‖) :=
    mul_le_mul h1 (hCdiff B) (norm_nonneg _) (mul_nonneg hCtp_pos (by positivity))
  exact (hCtp _ _).trans (h2.trans_eq (by ring))

private theorem ht2_bound
    {D : ι → Mat →L[ℝ] Mat} {A : Conn} {i j : ι}
    {Ctp Cbil Cdiff : ℝ} (hCtp_pos : 0 ≤ Ctp) (hCdiff_pos : 0 ≤ Cdiff)
    (hCtp : ∀ X Y : Mat, ‖tracePair X Y‖ ≤ Ctp * ‖X‖ * ‖Y‖)
    (hCbil : ∀ H B : Conn, ‖curvatureBilinear i j H B‖ ≤ Cbil * ‖H‖ * ‖B‖)
    (hCdiff : ∀ H : Conn, ‖curvatureDifferential D A i j H‖ ≤ Cdiff * ‖H‖)
    (H B : Conn) :
    ‖tracePair (curvatureDifferential D A i j H) (curvatureBilinear i j H B)‖ ≤
      (Ctp * Cdiff * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ := by
  have h1 : Ctp * ‖curvatureDifferential D A i j H‖ ≤ Ctp * (Cdiff * ‖H‖) :=
    mul_le_mul_of_nonneg_left (hCdiff H) hCtp_pos
  have h2 : Ctp * ‖curvatureDifferential D A i j H‖ * ‖curvatureBilinear i j H B‖ ≤
      Ctp * (Cdiff * ‖H‖) * (Cbil * ‖H‖ * ‖B‖) :=
    mul_le_mul h1 (hCbil H B) (norm_nonneg _)
      (mul_nonneg hCtp_pos (mul_nonneg hCdiff_pos (norm_nonneg _)))
  exact (hCtp _ _).trans (h2.trans_eq (by ring))

private theorem ht3_bound
    {i j : ι} {Ctp Cbil : ℝ} (hCtp_pos : 0 ≤ Ctp) (hCbil_pos : 0 ≤ Cbil)
    (hCtp : ∀ X Y : Mat, ‖tracePair X Y‖ ≤ Ctp * ‖X‖ * ‖Y‖)
    (hCbil : ∀ H B : Conn, ‖curvatureBilinear i j H B‖ ≤ Cbil * ‖H‖ * ‖B‖)
    (H B : Conn) (hH : ‖H‖ ≤ 1) :
    ‖tracePair (H i * H j - H j * H i) (curvatureBilinear i j H B)‖ ≤
      (2 * Ctp * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ := by
  have h1 : Ctp * ‖H i * H j - H j * H i‖ ≤ Ctp * (2 * (‖H‖ * ‖H‖)) :=
    mul_le_mul_of_nonneg_left (norm_commutator_le H i j) hCtp_pos
  have hbil1 : ‖curvatureBilinear i j H B‖ ≤ Cbil * ‖B‖ := by
    have hb := hCbil H B
    have hmul : Cbil * ‖H‖ ≤ Cbil * 1 := mul_le_mul_of_nonneg_left hH hCbil_pos
    exact hb.trans ((mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans_eq (by ring))
  have h2 : Ctp * ‖H i * H j - H j * H i‖ * ‖curvatureBilinear i j H B‖ ≤
      Ctp * (2 * (‖H‖ * ‖H‖)) * (Cbil * ‖B‖) :=
    mul_le_mul h1 hbil1 (norm_nonneg _) (mul_nonneg hCtp_pos (by positivity))
  exact (hCtp _ _).trans (h2.trans_eq (by ring))

private theorem norm_curvatureEnergyHessianTermErr_apply_le
    {D : ι → Mat →L[ℝ] Mat} {A : Conn} {i j : ι}
    {Ctp Cbil Cdiff : ℝ} (hCtp_pos : 0 ≤ Ctp) (hCbil_pos : 0 ≤ Cbil) (hCdiff_pos : 0 ≤ Cdiff)
    (hCtp : ∀ X Y : Mat, ‖tracePair X Y‖ ≤ Ctp * ‖X‖ * ‖Y‖)
    (hCbil : ∀ H B : Conn, ‖curvatureBilinear i j H B‖ ≤ Cbil * ‖H‖ * ‖B‖)
    (hCdiff : ∀ H : Conn, ‖curvatureDifferential D A i j H‖ ≤ Cdiff * ‖H‖)
    (H B : Conn) (hH : ‖H‖ ≤ 1) :
    ‖curvatureEnergyHessianTermErr D A i j H B‖ ≤
      (2 * Ctp * Cdiff + Ctp * Cdiff * Cbil + 2 * Ctp * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ := by
  have ht1 := ht1_bound hCtp_pos hCtp hCdiff H B
  have ht2 := ht2_bound hCtp_pos hCdiff_pos hCtp hCbil hCdiff H B
  have ht3 := ht3_bound hCtp_pos hCbil_pos hCtp hCbil H B hH
  have hsum : curvatureEnergyHessianTermErr D A i j H B =
      tracePair (H i * H j - H j * H i) (curvatureDifferential D A i j B) +
        tracePair (curvatureDifferential D A i j H) (curvatureBilinear i j H B) +
        tracePair (H i * H j - H j * H i) (curvatureBilinear i j H B) := rfl
  have htri :
      ‖tracePair (H i * H j - H j * H i) (curvatureDifferential D A i j B) +
          tracePair (curvatureDifferential D A i j H) (curvatureBilinear i j H B) +
          tracePair (H i * H j - H j * H i) (curvatureBilinear i j H B)‖ ≤
        (2 * Ctp * Cdiff) * (‖H‖ * ‖H‖) * ‖B‖ +
          (Ctp * Cdiff * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ +
          (2 * Ctp * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ := by
    have hna :
        ‖tracePair (H i * H j - H j * H i) (curvatureDifferential D A i j B) +
            tracePair (curvatureDifferential D A i j H) (curvatureBilinear i j H B) +
            tracePair (H i * H j - H j * H i) (curvatureBilinear i j H B)‖ ≤
          ‖tracePair (H i * H j - H j * H i) (curvatureDifferential D A i j B)‖ +
            ‖tracePair (curvatureDifferential D A i j H) (curvatureBilinear i j H B)‖ +
            ‖tracePair (H i * H j - H j * H i) (curvatureBilinear i j H B)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    exact hna.trans (add_le_add (add_le_add ht1 ht2) ht3)
  have hfac :
      (2 * Ctp * Cdiff) * (‖H‖ * ‖H‖) * ‖B‖ +
          (Ctp * Cdiff * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ +
          (2 * Ctp * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ =
        (2 * Ctp * Cdiff + Ctp * Cdiff * Cbil + 2 * Ctp * Cbil) * (‖H‖ * ‖H‖) * ‖B‖ := by
    ring
  rw [hsum]
  exact htri.trans_eq hfac

private theorem norm_curvatureEnergyHessianTermErr_le
    (D : ι → Mat →L[ℝ] Mat) (A : Conn) (i j : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Conn, ‖H‖ ≤ 1 →
      ‖curvatureEnergyHessianTermErr D A i j H‖ ≤ C * (‖H‖ * ‖H‖) := by
  obtain ⟨Ctp, hCtp_pos, hCtp⟩ := (tracePair (n := n)).isBoundedBilinearMap.bound
  obtain ⟨Cbil, hCbil_pos, hCbil⟩ :=
    (curvatureBilinear (ι := ι) (n := n) i j).isBoundedBilinearMap.bound
  obtain ⟨Cdiff, hCdiff_pos, hCdiff⟩ := (curvatureDifferential D A i j).bound
  let C : ℝ := 2 * Ctp * Cdiff + Ctp * Cdiff * Cbil + 2 * Ctp * Cbil
  refine ⟨C, by positivity, fun H hH => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro B
  exact norm_curvatureEnergyHessianTermErr_apply_le
    hCtp_pos.le hCbil_pos.le hCdiff_pos.le
    (fun X Y => (hCtp X Y).trans_eq (by ring))
    (fun H' B' => (hCbil H' B').trans_eq (by ring))
    hCdiff H B hH

private theorem norm_curvatureEnergyHessianSumErr_le
    (D : ι → Mat →L[ℝ] Mat) (A : Conn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : Conn, ‖H‖ ≤ 1 →
      ‖∑ i : ι, ∑ j : ι, curvatureEnergyHessianTermErr D A i j H‖ ≤ C * (‖H‖ * ‖H‖) := by
  have hterm := fun i j => norm_curvatureEnergyHessianTermErr_le D A i j
  choose C hC_nonneg hC using hterm
  refine ⟨∑ i : ι, ∑ j : ι, C i j,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC_nonneg i j,
    fun H hH => ?_⟩
  have h1 : ‖∑ i : ι, ∑ j : ι, curvatureEnergyHessianTermErr D A i j H‖ ≤
      ∑ i : ι, ‖∑ j : ι, curvatureEnergyHessianTermErr D A i j H‖ := norm_sum_le _ _
  have h2 : ∑ i : ι, ‖∑ j : ι, curvatureEnergyHessianTermErr D A i j H‖ ≤
      ∑ i : ι, ∑ j : ι, ‖curvatureEnergyHessianTermErr D A i j H‖ :=
    Finset.sum_le_sum fun i _ => norm_sum_le _ _
  have h3 : ∑ i : ι, ∑ j : ι, ‖curvatureEnergyHessianTermErr D A i j H‖ ≤
      ∑ i : ι, ∑ j : ι, C i j * (‖H‖ * ‖H‖) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hC i j H hH
  have h4 : (∑ i : ι, ∑ j : ι, C i j * (‖H‖ * ‖H‖)) =
      (∑ i : ι, ∑ j : ι, C i j) * (‖H‖ * ‖H‖) := by
    simp_rw [← Finset.sum_mul]
  exact ((h1.trans h2).trans h3).trans_eq h4

theorem hasFDerivAt_curvatureEnergyDifferential
    (D : ι → Mat →L[ℝ] Mat) (A : Conn) :
    HasFDerivAt (curvatureEnergyDifferential D) (curvatureEnergyHessian D A) A := by
  obtain ⟨C, hC_nonneg, hC⟩ := norm_curvatureEnergyHessianSumErr_le D A
  have hnorm1 : (fun H : Conn => ‖H‖) =o[nhds (0 : Conn)] (fun _ : Conn => (1 : ℝ)) :=
    Asymptotics.isLittleO_of_tendsto (fun _ h => absurd h one_ne_zero)
      (by simpa only [Real.norm_eq_abs, abs_norm, norm_one, div_one] using
        (tendsto_norm_zero (E := Conn)))
  have hnorm2 : (fun H : Conn => ‖H‖ * ‖H‖) =o[nhds (0 : Conn)] (fun H : Conn => ‖H‖) := by
    simpa only [mul_one] using
      (Asymptotics.isBigO_refl (fun H : Conn => ‖H‖) (nhds (0 : Conn))).mul_isLittleO hnorm1
  have hsq : (fun H : Conn => C * (‖H‖ * ‖H‖)) =o[nhds (0 : Conn)] (fun H : Conn => H) :=
    Asymptotics.isLittleO_norm_right.mp (hnorm2.const_mul_left C)
  have hbig :
      (fun H : Conn => ∑ i : ι, ∑ j : ι, curvatureEnergyHessianTermErr D A i j H) =O[nhds (0 : Conn)]
        (fun H : Conn => C * (‖H‖ * ‖H‖)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Conn) zero_lt_one] with H hH
    rw [Metric.mem_ball, dist_zero_right] at hH
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg hC_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    exact hC H hH.le
  refine (hasFDerivAt_iff_isLittleO_nhds_zero
    (𝕜 := ℝ) (E := Conn) (F := Conn →L[ℝ] ℝ)).mpr ?_
  simp_rw [curvatureEnergyDifferential_sub_hessian_eq]
  exact hbig.trans_isLittleO hsq

/-- Native Fréchet differentiation of the native first derivative. -/
theorem hasFDerivAt_fderiv_curvatureEnergy
    (D : ι → Mat →L[ℝ] Mat) (A : Conn) :
    HasFDerivAt (fderiv ℝ (curvatureEnergy D)) (curvatureEnergyHessian D A) A := by
  have h : fderiv ℝ (curvatureEnergy D) = curvatureEnergyDifferential D :=
    funext fun B => (hasFDerivAt_curvatureEnergy D B).fderiv
  rw [h]
  exact hasFDerivAt_curvatureEnergyDifferential D A

theorem fderiv2_curvatureEnergy_apply
    (D : ι → Mat →L[ℝ] Mat) (A B C : Conn) :
    fderiv ℝ (fderiv ℝ (curvatureEnergy D)) A B C = ∑ i, ∑ j,
      (tracePair (curvatureDifferential D A i j B) (curvatureDifferential D A i j C) +
        tracePair (curvatureEntry D A i j) (curvatureBilinear i j B C)) := by
  rw [(hasFDerivAt_fderiv_curvatureEnergy D A).fderiv, curvatureEnergyHessian_apply]

theorem curvatureEnergyHessian_symmetric
    (D : ι → Mat →L[ℝ] Mat) (A B C : Conn) :
    curvatureEnergyHessian D A B C = curvatureEnergyHessian D A C B := by
  simp only [curvatureEnergyHessian_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [tracePair_comm (curvatureDifferential D A i j B), curvatureBilinear_comm i j B C]

/-- The diagonal Hessian retains the full curvature-commutator correction. -/
theorem fderiv2_curvatureEnergy_self
    (D : ι → Mat →L[ℝ] Mat) (A B : Conn) :
    fderiv ℝ (fderiv ℝ (curvatureEnergy D)) A B B = ∑ i, ∑ j,
      (tracePair (curvatureDifferential D A i j B) (curvatureDifferential D A i j B) +
        2 * tracePair (curvatureEntry D A i j) (B i * B j - B j * B i)) := by
  simp only [fderiv2_curvatureEnergy_apply, curvatureBilinear_self, map_smul, smul_eq_mul]

/-- Flatness removes the background-curvature correction. -/
theorem fderiv2_curvatureEnergy_of_flat
    (D : ι → Mat →L[ℝ] Mat) (A B C : Conn)
    (hA : ∀ i j, curvatureEntry D A i j = 0) :
    fderiv ℝ (fderiv ℝ (curvatureEnergy D)) A B C =
      ∑ i, ∑ j, tracePair (curvatureDifferential D A i j B)
        (curvatureDifferential D A i j C) := by
  simp only [fderiv2_curvatureEnergy_apply, hA, map_zero, zero_apply, add_zero]

theorem fderiv2_curvatureEnergy_nonneg_of_flat
    (D : ι → Mat →L[ℝ] Mat) (A B : Conn)
    (hA : ∀ i j, curvatureEntry D A i j = 0) :
    0 ≤ fderiv ℝ (fderiv ℝ (curvatureEnergy D)) A B B := by
  rw [fderiv2_curvatureEnergy_of_flat D A B B hA]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => tracePair_self_nonneg _

theorem fderiv2_curvatureEnergy_eq_zero_iff_of_flat
    (D : ι → Mat →L[ℝ] Mat) (A B : Conn)
    (hA : ∀ i j, curvatureEntry D A i j = 0) :
    fderiv ℝ (fderiv ℝ (curvatureEnergy D)) A B B = 0 ↔
      ∀ i j, curvatureDifferential D A i j B = 0 := by
  rw [fderiv2_curvatureEnergy_of_flat D A B B hA]
  simp only [Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => tracePair_self_nonneg _)),
    Finset.mem_univ, forall_true_left]
  apply forall_congr'
  intro i
  simp only [Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => tracePair_self_nonneg (curvatureDifferential D A i j B)),
    Finset.mem_univ, forall_true_left, tracePair_self_eq_zero_iff]

end InfoGeometry.Geometry.MatrixCurvatureEnergy
