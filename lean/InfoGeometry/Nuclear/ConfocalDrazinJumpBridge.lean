/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker
import InfoGeometry.Nuclear.EllipsoidKleinDrazinJump

/-!
# Confocal Resolvent Chamber Separation & Nix–Swiatecki Drazin Index Jump Bridge

Connects `ConfocalVolumeNixSwiateckiPlucker` and `EllipsoidKleinDrazinJump`:
1. **4-Chamber Sylvester Sign Separation** of `confocalResolvent`, separating the
   ellipsoid chamber `(+,+,+)` from the two-sheet hyperboloid chamber `(+,-,-)` even
   though both have `det > 0`.
2. **Volume-Conserving Ellipsoid Null Shell (`R = 1`) → Exact Drazin Index 1** on the
   Hermitian Minkowski slice `Herm₂(ℂ)` with trace-`1` rank-`1` projector `smoothShellProj`.
3. **Nix–Swiatecki Open Neck (`R = 1`) vs. Pinched Scission Cone (`R = 0`)**:
   exact Drazin index jump `1 → 2` and `GL₂(ℝ)` conjugacy to `jordanNilpotent2 ℝ`,
   instantiated on `sampleNixSwiateckiSeam`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.ConfocalDrazinJumpBridge

open Matrix
open InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil
open InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker
open InfoGeometry.Nuclear.EllipsoidKleinDrazinJump

/-! ## 1. Four-Chamber Sylvester Sign Separation of `confocalResolvent` -/

theorem confocalResolvent_signs_ellipsoid (p : ConfocalTriaxialAxes) {lam : ℝ}
    (hlam : lam < p.c ^ 2) :
    0 < confocalResolvent p lam 0 0 ∧
      0 < confocalResolvent p lam 1 1 ∧
      0 < confocalResolvent p lam 2 2 ∧
      0 < (confocalResolvent p lam).det := by
  have hc : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have ha : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  refine ⟨?_, ?_, ?_, confocalResolvent_det_pos_ellipsoid p hlam⟩ <;>
    simp [confocalResolvent, inv_pos, ha, hb, hc]

theorem confocalResolvent_signs_hyperboloid1 (p : ConfocalTriaxialAxes) {lam : ℝ}
    (h1 : p.c ^ 2 < lam) (h2 : lam < p.b ^ 2) :
    0 < confocalResolvent p lam 0 0 ∧
      0 < confocalResolvent p lam 1 1 ∧
      confocalResolvent p lam 2 2 < 0 ∧
      (confocalResolvent p lam).det < 0 := by
  have hc : p.c ^ 2 - lam < 0 := sub_neg.mpr h1
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr h2
  have ha : 0 < p.a ^ 2 - lam := sub_pos.mpr (lt_trans h2 p.hb2_lt_ha2)
  refine ⟨?_, ?_, ?_, confocalResolvent_det_neg_hyperboloid1 p h1 h2⟩ <;>
    simp [confocalResolvent, inv_pos, inv_lt_zero, ha, hb, hc]

theorem confocalResolvent_signs_hyperboloid2 (p : ConfocalTriaxialAxes) {lam : ℝ}
    (h1 : p.b ^ 2 < lam) (h2 : lam < p.a ^ 2) :
    0 < confocalResolvent p lam 0 0 ∧
      confocalResolvent p lam 1 1 < 0 ∧
      confocalResolvent p lam 2 2 < 0 ∧
      0 < (confocalResolvent p lam).det := by
  have hc : p.c ^ 2 - lam < 0 := sub_neg.mpr (lt_trans p.hc2_lt_hb2 h1)
  have hb : p.b ^ 2 - lam < 0 := sub_neg.mpr h1
  have ha : 0 < p.a ^ 2 - lam := sub_pos.mpr h2
  refine ⟨?_, ?_, ?_, confocalResolvent_det_pos_hyperboloid2 p h1 h2⟩ <;>
    simp [confocalResolvent, inv_pos, inv_lt_zero, ha, hb, hc]

theorem confocalResolvent_signs_exterior (p : ConfocalTriaxialAxes) {lam : ℝ}
    (hlam : p.a ^ 2 < lam) :
    confocalResolvent p lam 0 0 < 0 ∧
      confocalResolvent p lam 1 1 < 0 ∧
      confocalResolvent p lam 2 2 < 0 ∧
      (confocalResolvent p lam).det < 0 := by
  have ha : p.a ^ 2 - lam < 0 := sub_neg.mpr hlam
  have hb : p.b ^ 2 - lam < 0 := sub_neg.mpr (lt_trans p.hb2_lt_ha2 hlam)
  have hc : p.c ^ 2 - lam < 0 :=
    sub_neg.mpr (lt_trans (lt_trans p.hc2_lt_hb2 p.hb2_lt_ha2) hlam)
  refine ⟨?_, ?_, ?_, confocalResolvent_det_neg_exterior p hlam⟩ <;>
    simp [confocalResolvent, inv_lt_zero, ha, hb, hc]

/-! ## 2. Volume-Conserving Ellipsoid Null Shell (`R = 1`) → Exact Drazin Index `1` -/

private theorem scalar_shell_det_zero {u0 u1 u2 : ℝ}
    (h : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1) :
    (1 : ℝ) ^ 2 - u0 ^ 2 - u1 ^ 2 - u2 ^ 2 = 0 := by
  linear_combination -h

theorem volumeConserving_hermitian_nullShell_drazinIndex_one
    (p : ConfocalTriaxialAxes) (lam R0 : ℝ)
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) (x : Fin 3 → ℝ)
    (hshell : volumeScale p lam R0 ^ 2 * confocalQuadForm p lam x = 1) :
    let M := volumeConservingWhitening p lam R0 hlam hR0
    let X := spacetimeSolder 1 (M.L.mulVec x)
    HasExactDrazinIndex X 1 ∧
      X.trace = 2 ∧
      (smoothShellProj X).trace = 1 := by
  intro M X
  have hp01 : (EllipsoidKleinPluckerSoldering.ellipsoidPlucker M.R M.L x).p01 = 0 :=
    (volumeConserving_shell_iff_p01_zero p lam R0 hlam hR0 x).mp hshell
  have hnorm_sq : dotProduct (M.L.mulVec x) (M.L.mulVec x) = 1 := by
    have hq := volumeConserving_quadForm_eq p lam R0 hlam hR0 x
    rw [hshell,
      EllipsoidKleinPluckerSoldering.ellipsoid_quad_form_eq_whitened_norm_sq] at hq
    exact hq
  have hsum : (M.L.mulVec x 0) ^ 2 + (M.L.mulVec x 1) ^ 2 + (M.L.mulVec x 2) ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hnorm_sq
  have hdetX : X.det = 0 := by
    dsimp only [X]
    rw [det_spacetimeSolder, scalar_shell_det_zero hsum, Complex.ofReal_zero]
  have htrX : X.trace = 2 := by
    dsimp only [X]
    rw [trace_spacetimeSolder]
    norm_num
  have htr_ne : X.trace ≠ 0 := by
    rw [htrX]
    norm_num
  have _ := hp01
  exact ⟨hasExactDrazinIndex_one_of_smoothNullShell hdetX htr_ne,
         htrX,
         trace_smoothShellProj htr_ne⟩

/-! ## 3. Nix–Swiatecki Open Neck (`R = 1`) vs. Scission Cone (`R = 0`) Jump -/

/-- Axis permutation moving the symmetry axis `x₂ = z` into slot `0` for `splitScissionSolder`. -/
def neckPerm (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 2, x 0, x 1]

/-- Diagonal whitening matrix for the Nix–Swiatecki one-sheet hyperboloid neck. -/
def neckWhiteningMatrix (s : NixSwiateckiSeamParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![s.c2⁻¹, s.a2⁻¹, s.a2⁻¹]

private theorem scalar_neck_quad_eq {a2 c2 x0 x1 x2 : ℝ} :
    (a2⁻¹ * x0) ^ 2 + (a2⁻¹ * x1) ^ 2 - (c2⁻¹ * x2) ^ 2 =
      x0 ^ 2 / a2 ^ 2 + x1 ^ 2 / a2 ^ 2 - x2 ^ 2 / c2 ^ 2 := by
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  ring

theorem neckWhitening_quadForm_eq (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) :
    (neckWhiteningMatrix s *ᵥ neckPerm x) 1 ^ 2 +
      (neckWhiteningMatrix s *ᵥ neckPerm x) 2 ^ 2 -
      (neckWhiteningMatrix s *ᵥ neckPerm x) 0 ^ 2 = neckQuadForm s x := by
  have h0 : (neckWhiteningMatrix s *ᵥ neckPerm x) 0 = s.c2⁻¹ * x 2 := by
    simp [neckWhiteningMatrix, neckPerm, Matrix.mulVec_diagonal]
  have h1 : (neckWhiteningMatrix s *ᵥ neckPerm x) 1 = s.a2⁻¹ * x 0 := by
    simp [neckWhiteningMatrix, neckPerm, Matrix.mulVec_diagonal]
  have h2 : (neckWhiteningMatrix s *ᵥ neckPerm x) 2 = s.a2⁻¹ * x 1 := by
    simp [neckWhiteningMatrix, neckPerm, Matrix.mulVec_diagonal]
  rw [h0, h1, h2, neckQuadForm]
  exact scalar_neck_quad_eq

theorem nixSwiatecki_openNeck_drazinIndex_one (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ)
    (hneck : neckQuadForm s x = 1) :
    HasExactDrazinIndex (splitScissionSolder 1 (neckWhiteningMatrix s) (neckPerm x)) 1 := by
  refine splitScissionNeck_hasExactDrazinIndex_one one_ne_zero (neckWhiteningMatrix s)
    (neckPerm x) ?_
  rw [neckWhitening_quadForm_eq, hneck, one_pow]

theorem nixSwiatecki_pinchedCone_drazinJump_two (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ)
    (hcone : neckQuadForm s x = 0) (hx : x ≠ 0) :
    let X := splitScissionSolder 0 (neckWhiteningMatrix s) (neckPerm x)
    HasExactDrazinIndex X 2 ∧
      X ^ 2 = 0 ∧
      ∃ P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
        (↑P⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * X * (↑P : Matrix (Fin 2) (Fin 2) ℝ) =
          jordanNilpotent2 ℝ := by
  have hu : neckWhiteningMatrix s *ᵥ neckPerm x ≠ 0 := by
    intro h0
    apply hx
    have h00 : s.c2⁻¹ * x 2 = 0 := by
      simpa [neckWhiteningMatrix, neckPerm, Matrix.mulVec_diagonal] using congrFun h0 0
    have h01 : s.a2⁻¹ * x 0 = 0 := by
      simpa [neckWhiteningMatrix, neckPerm, Matrix.mulVec_diagonal] using congrFun h0 1
    have h02 : s.a2⁻¹ * x 1 = 0 := by
      simpa [neckWhiteningMatrix, neckPerm, Matrix.mulVec_diagonal] using congrFun h0 2
    have hx2 : x 2 = 0 := (mul_eq_zero.mp h00).resolve_left (inv_ne_zero s.hc2.ne')
    have hx0 : x 0 = 0 := (mul_eq_zero.mp h01).resolve_left (inv_ne_zero s.ha2.ne')
    have hx1 : x 1 = 0 := (mul_eq_zero.mp h02).resolve_left (inv_ne_zero s.ha2.ne')
    ext k
    rcases fin3_cases k with rfl | rfl | rfl
    · exact hx0
    · exact hx1
    · exact hx2
  refine splitScissionCone_drazinJump_two (neckWhiteningMatrix s) (neckPerm x) ?_ hu
  rw [neckWhitening_quadForm_eq, hcone]

/-- Concrete witness on `sampleNixSwiateckiSeam` (`a₂ = 2, c₂ = 2`):
    the open seam point `(√5, 0, 1)` has exact Drazin index `1`, while the pinched cone
    generator `(1, 0, 1)` jumps to exact Drazin index `2` and Jordan block `J₂`. -/
theorem sampleNixSwiateckiSeam_open_vs_pinched_jump :
    HasExactDrazinIndex
      (splitScissionSolder 1 (neckWhiteningMatrix sampleNixSwiateckiSeam)
        (neckPerm ![Real.sqrt 5, 0, 1])) 1 ∧
    HasExactDrazinIndex
      (splitScissionSolder 0 (neckWhiteningMatrix sampleNixSwiateckiSeam)
        (neckPerm ![1, 0, 1])) 2 := by
  refine ⟨?_, ?_⟩
  · refine nixSwiatecki_openNeck_drazinIndex_one sampleNixSwiateckiSeam ![Real.sqrt 5, 0, 1] ?_
    simp [neckQuadForm, sampleNixSwiateckiSeam]
    norm_num
  · have hcone : neckQuadForm sampleNixSwiateckiSeam ![1, 0, 1] = 0 := by
      simp [neckQuadForm, sampleNixSwiateckiSeam]
    have hne : (![1, 0, 1] : Fin 3 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 0
      norm_num at this
    exact (nixSwiatecki_pinchedCone_drazinJump_two sampleNixSwiateckiSeam
      ![1, 0, 1] hcone hne).1

end InfoGeometry.Nuclear.ConfocalDrazinJumpBridge
