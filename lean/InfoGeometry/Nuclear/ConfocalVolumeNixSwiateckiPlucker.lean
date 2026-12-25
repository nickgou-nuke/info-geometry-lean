/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil

/-!
# Volume-Conserving Confocal Pencil, Resolvent Sign Flips & Nix–Swiatecki Seam on `Q₄`

Extends `InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil` with three nuclear-shape
constraints mapped directly onto the Plücker–Klein quadric `kleinQ P = 0`:

1. **Volume-conserving unimodular confocal pencil (`λ < c²`, `R₀ > 0`):**
   rescales the confocal whitening factor by `s = (confocalDet p λ)^(1/6) / R₀`,
   proving `L.det = R₀⁻¹ ^ 3` (constant nuclear volume `4/3 π R₀³`), exact quadratic-form
   scaling, `kleinQ = 0`, and `p01 = 0` shell equivalence.
2. **`confocalResolvent` & focal determinant sign-flip lemmas:**
   constructs `diag((a² - λ)⁻¹, (b² - λ)⁻¹, (c² - λ)⁻¹)`, characterizes its poles
   `confocalDet p λ = 0 ↔ λ = a² ∨ λ = b² ∨ λ = c²`, computes `det = (confocalDet p λ)⁻¹`,
   and proves the alternating sign pattern `(+, -, +, -)` across the four regimes separated
   by `c² < b² < a²`.
3. **Nix–Swiatecki `C¹` three-quadratic-surface seam on `kleinQ = 0`:**
   matches a compact spheroidal end-cap (`ellipsoidPlucker`) to a central one-sheet
   hyperboloid scission neck (`hyperboloidPlucker`) along the circle `z = zs`, proving
   both lie on `kleinQ = 0`, `C⁰` radius matching (`p01 = 0` simultaneously), and `C¹`
   normal collinearity (`a₁² • capNormal = a₂² • neckNormal`) at every point of the seam.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker

open scoped Matrix
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Projective.Quadrics.AffineSlices
open InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
open InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil

/-! ## 1. Volume-Conserving Unimodular Confocal Pencil -/

/-- Product of the three confocal semi-axis squares `(a² - λ)(b² - λ)(c² - λ)`. -/
def confocalDet (p : ConfocalTriaxialAxes) (lam : ℝ) : ℝ :=
  (p.a ^ 2 - lam) * (p.b ^ 2 - lam) * (p.c ^ 2 - lam)

theorem confocalDet_pos_of_lt_c2 (p : ConfocalTriaxialAxes) {lam : ℝ}
    (hlam : lam < p.c ^ 2) : 0 < confocalDet p lam := by
  have hc : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have ha : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  exact mul_pos (mul_pos ha hb) hc

/-- Volume-conserving scaling factor `s = (confocalDet p λ)^(1/6) / R₀`. -/
def volumeScale (p : ConfocalTriaxialAxes) (lam R0 : ℝ) : ℝ :=
  (confocalDet p lam) ^ ((1 : ℝ) / 6) / R0

theorem volumeScale_pos (p : ConfocalTriaxialAxes) {lam R0 : ℝ}
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) : 0 < volumeScale p lam R0 := by
  unfold volumeScale
  exact div_pos (Real.rpow_pos_of_pos (confocalDet_pos_of_lt_c2 p hlam) _) hR0

/-- Volume-conserving `DikinMetricWhitening` (`R = 1`, `det L = R₀⁻³`) for the
confocal ellipsoid regime `λ < c²`. The normalization is deliberate: `L x` is
dimensionless, so the soldering radius remains one when this whitening is used. -/
def volumeConservingWhitening (p : ConfocalTriaxialAxes) (lam R0 : ℝ)
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) : DikinMetricWhitening where
  R := 1
  hR := zero_lt_one
  L := Matrix.diagonal
    ![volumeScale p lam R0 / Real.sqrt (p.a ^ 2 - lam),
      volumeScale p lam R0 / Real.sqrt (p.b ^ 2 - lam),
      volumeScale p lam R0 / Real.sqrt (p.c ^ 2 - lam)]
  hL := by
    have hc : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
    have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
    have ha : 0 < p.a ^ 2 - lam :=
      sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
    have hs : 0 < volumeScale p lam R0 := volumeScale_pos p hlam hR0
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    refine IsUnit.mk0 _ ?_
    exact mul_ne_zero
      (mul_ne_zero (div_ne_zero hs.ne' (Real.sqrt_pos.mpr ha).ne')
        (div_ne_zero hs.ne' (Real.sqrt_pos.mpr hb).ne'))
      (div_ne_zero hs.ne' (Real.sqrt_pos.mpr hc).ne')

@[simp] theorem volumeConservingWhitening_radius_eq_one (p : ConfocalTriaxialAxes)
    (lam R0 : ℝ) (_hlam : lam < p.c ^ 2) (_hR0 : 0 < R0) :
    (volumeConservingWhitening p lam R0 _hlam _hR0).R = 1 := rfl

/-- The physical semi-axes are the reciprocals of the diagonal whitening entries. -/
def volumeConservingSemiAxes (p : ConfocalTriaxialAxes) (lam R0 : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (p.a ^ 2 - lam) / volumeScale p lam R0,
    Real.sqrt (p.b ^ 2 - lam) / volumeScale p lam R0,
    Real.sqrt (p.c ^ 2 - lam) / volumeScale p lam R0]

theorem volumeConservingWhitening_det_eq (p : ConfocalTriaxialAxes) (lam R0 : ℝ)
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) :
    (volumeConservingWhitening p lam R0 hlam hR0).L.det = R0⁻¹ ^ 3 := by
  have hc : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have ha : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  have hd_pos : 0 < confocalDet p lam := confocalDet_pos_of_lt_c2 p hlam
  have hs3 : volumeScale p lam R0 ^ 3 = Real.sqrt (confocalDet p lam) / R0 ^ 3 := by
    unfold volumeScale
    rw [div_pow, ← Real.rpow_natCast ((confocalDet p lam) ^ ((1 : ℝ) / 6)) 3,
      ← Real.rpow_mul hd_pos.le,
      show ((1 : ℝ) / 6) * (3 : ℕ) = (1 : ℝ) / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hsqrt_prod :
      Real.sqrt (p.a ^ 2 - lam) * Real.sqrt (p.b ^ 2 - lam) * Real.sqrt (p.c ^ 2 - lam) =
        Real.sqrt (confocalDet p lam) := by
    rw [← Real.sqrt_mul ha.le, ← Real.sqrt_mul (mul_pos ha hb).le]
    rfl
  have hsqrt_ne : Real.sqrt (confocalDet p lam) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  rw [volumeConservingWhitening, Matrix.det_diagonal, Fin.prod_univ_three]
  have h2 :
      (![volumeScale p lam R0 / Real.sqrt (p.a ^ 2 - lam),
          volumeScale p lam R0 / Real.sqrt (p.b ^ 2 - lam),
          volumeScale p lam R0 / Real.sqrt (p.c ^ 2 - lam)] : Fin 3 → ℝ) 2 =
        volumeScale p lam R0 / Real.sqrt (p.c ^ 2 - lam) := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  calc (volumeScale p lam R0 / Real.sqrt (p.a ^ 2 - lam)) *
          (volumeScale p lam R0 / Real.sqrt (p.b ^ 2 - lam)) *
          (volumeScale p lam R0 / Real.sqrt (p.c ^ 2 - lam))
      = volumeScale p lam R0 ^ 3 /
          (Real.sqrt (p.a ^ 2 - lam) * Real.sqrt (p.b ^ 2 - lam) * Real.sqrt (p.c ^ 2 - lam)) := by
          ring
    _ = (Real.sqrt (confocalDet p lam) / R0 ^ 3) / Real.sqrt (confocalDet p lam) := by
          rw [hs3, hsqrt_prod]
    _ = R0⁻¹ ^ 3 := by
          field_simp [hsqrt_ne, hR0.ne']

/-- The three semi-axes of the volume-normalized confocal ellipsoid have product `R₀³`,
independent of the confocal parameter `λ`. -/
theorem volumeConserving_semiAxes_prod_eq_R0_cubed (p : ConfocalTriaxialAxes)
    (lam R0 : ℝ) (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) :
    (∏ i : Fin 3, volumeConservingSemiAxes p lam R0 i) = R0 ^ 3 := by
  have ha : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have hc : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hd : 0 < confocalDet p lam := confocalDet_pos_of_lt_c2 p hlam
  have hs3 : volumeScale p lam R0 ^ 3 = Real.sqrt (confocalDet p lam) / R0 ^ 3 := by
    unfold volumeScale
    rw [div_pow, ← Real.rpow_natCast ((confocalDet p lam) ^ ((1 : ℝ) / 6)) 3,
      ← Real.rpow_mul hd.le,
      show ((1 : ℝ) / 6) * (3 : ℕ) = (1 : ℝ) / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
  have hsqrt_prod :
      Real.sqrt (p.a ^ 2 - lam) * Real.sqrt (p.b ^ 2 - lam) *
        Real.sqrt (p.c ^ 2 - lam) = Real.sqrt (confocalDet p lam) := by
    rw [← Real.sqrt_mul ha.le, ← Real.sqrt_mul (mul_pos ha hb).le]
    rfl
  have hs_ne : volumeScale p lam R0 ≠ 0 := (volumeScale_pos p hlam hR0).ne'
  have hsqrt_ne : Real.sqrt (confocalDet p lam) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have h0 : volumeConservingSemiAxes p lam R0 0 =
      Real.sqrt (p.a ^ 2 - lam) / volumeScale p lam R0 := rfl
  have h1 : volumeConservingSemiAxes p lam R0 1 =
      Real.sqrt (p.b ^ 2 - lam) / volumeScale p lam R0 := rfl
  have h2 : volumeConservingSemiAxes p lam R0 2 =
      Real.sqrt (p.c ^ 2 - lam) / volumeScale p lam R0 := rfl
  rw [Fin.prod_univ_three, h0, h1, h2]
  calc (Real.sqrt (p.a ^ 2 - lam) / volumeScale p lam R0) *
        (Real.sqrt (p.b ^ 2 - lam) / volumeScale p lam R0) *
        (Real.sqrt (p.c ^ 2 - lam) / volumeScale p lam R0)
      = (Real.sqrt (p.a ^ 2 - lam) * Real.sqrt (p.b ^ 2 - lam) *
          Real.sqrt (p.c ^ 2 - lam)) / volumeScale p lam R0 ^ 3 := by ring
    _ = Real.sqrt (confocalDet p lam) / volumeScale p lam R0 ^ 3 := by rw [hsqrt_prod]
    _ = R0 ^ 3 := by rw [hs3]; field_simp [hsqrt_ne, hR0.ne']

theorem volumeConserving_quadForm_eq (p : ConfocalTriaxialAxes) (lam R0 : ℝ)
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm (volumeConservingWhitening p lam R0 hlam hR0) x =
      volumeScale p lam R0 ^ 2 * confocalQuadForm p lam x := by
  have hc : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have ha : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  rw [ellipsoid_quad_form_eq_whitened_norm_sq]
  have h2 :
      (![volumeScale p lam R0 / Real.sqrt (p.a ^ 2 - lam),
          volumeScale p lam R0 / Real.sqrt (p.b ^ 2 - lam),
          volumeScale p lam R0 / Real.sqrt (p.c ^ 2 - lam)] : Fin 3 → ℝ) 2 =
        volumeScale p lam R0 / Real.sqrt (p.c ^ 2 - lam) := rfl
  simp only [volumeConservingWhitening, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  unfold confocalQuadForm
  have hmul : ∀ (s r t : ℝ), (s / t * r) * (s / t * r) = s ^ 2 * (r ^ 2 / t ^ 2) := by
    intro s r t; ring
  rw [hmul, hmul, hmul, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, Real.sq_sqrt hc.le]
  ring

theorem volumeConserving_plucker_on_klein (p : ConfocalTriaxialAxes) (lam R0 : ℝ)
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) (x : Fin 3 → ℝ) :
    let M := volumeConservingWhitening p lam R0 hlam hR0
    kleinQ (ellipsoidPlucker M.R M.L x) = 0 :=
  ellipsoid_plucker_on_klein (volumeConservingWhitening p lam R0 hlam hR0) x

theorem volumeConserving_shell_iff_p01_zero (p : ConfocalTriaxialAxes) (lam R0 : ℝ)
    (hlam : lam < p.c ^ 2) (hR0 : 0 < R0) (x : Fin 3 → ℝ) :
    let M := volumeConservingWhitening p lam R0 hlam hR0
    volumeScale p lam R0 ^ 2 * confocalQuadForm p lam x = 1 ↔
      (ellipsoidPlucker M.R M.L x).p01 = 0 := by
  dsimp only
  rw [← volumeConserving_quadForm_eq p lam R0 hlam hR0 x]
  simpa [volumeConservingWhitening] using
    ellipsoid_shell_iff_klein_p01_zero (volumeConservingWhitening p lam R0 hlam hR0) x

/-! ## 2. Confocal Resolvent & Focal Determinant Sign-Flip Lemmas -/

/-- Diagonal confocal resolvent `(diag(a², b², c²) - λ I)⁻¹`. -/
def confocalResolvent (p : ConfocalTriaxialAxes) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![(p.a ^ 2 - lam)⁻¹, (p.b ^ 2 - lam)⁻¹, (p.c ^ 2 - lam)⁻¹]

theorem confocalDet_eq_zero_iff (p : ConfocalTriaxialAxes) (lam : ℝ) :
    confocalDet p lam = 0 ↔ lam = p.a ^ 2 ∨ lam = p.b ^ 2 ∨ lam = p.c ^ 2 := by
  unfold confocalDet
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
  tauto

theorem confocalResolvent_det (p : ConfocalTriaxialAxes) (lam : ℝ) :
    (confocalResolvent p lam).det = (confocalDet p lam)⁻¹ := by
  rw [confocalResolvent, Matrix.det_diagonal, Fin.prod_univ_three]
  have h2 :
      (![(p.a ^ 2 - lam)⁻¹, (p.b ^ 2 - lam)⁻¹, (p.c ^ 2 - lam)⁻¹] : Fin 3 → ℝ) 2 =
        (p.c ^ 2 - lam)⁻¹ := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  unfold confocalDet
  rw [mul_inv, mul_inv]

theorem confocalResolvent_quadForm_eq (p : ConfocalTriaxialAxes) (lam : ℝ) (x : Fin 3 → ℝ) :
    dotProduct x (confocalResolvent p lam *ᵥ x) = confocalQuadForm p lam x := by
  have h2 :
      (![(p.a ^ 2 - lam)⁻¹, (p.b ^ 2 - lam)⁻¹, (p.c ^ 2 - lam)⁻¹] : Fin 3 → ℝ) 2 =
        (p.c ^ 2 - lam)⁻¹ := rfl
  simp only [confocalResolvent, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  unfold confocalQuadForm
  simp only [div_eq_mul_inv]
  ring

theorem confocalResolvent_det_pos_ellipsoid (p : ConfocalTriaxialAxes) {lam : ℝ}
    (hlam : lam < p.c ^ 2) : 0 < (confocalResolvent p lam).det := by
  rw [confocalResolvent_det]
  exact inv_pos.mpr (confocalDet_pos_of_lt_c2 p hlam)

theorem confocalResolvent_det_neg_hyperboloid1 (p : ConfocalTriaxialAxes) {lam : ℝ}
    (h1 : p.c ^ 2 < lam) (h2 : lam < p.b ^ 2) : (confocalResolvent p lam).det < 0 := by
  have hc : p.c ^ 2 - lam < 0 := sub_neg.mpr h1
  have hb : 0 < p.b ^ 2 - lam := sub_pos.mpr h2
  have ha : 0 < p.a ^ 2 - lam := sub_pos.mpr (lt_trans h2 p.hb2_lt_ha2)
  rw [confocalResolvent_det]
  exact inv_lt_zero.mpr (mul_neg_of_pos_of_neg (mul_pos ha hb) hc)

theorem confocalResolvent_det_pos_hyperboloid2 (p : ConfocalTriaxialAxes) {lam : ℝ}
    (h1 : p.b ^ 2 < lam) (h2 : lam < p.a ^ 2) : 0 < (confocalResolvent p lam).det := by
  have hc : p.c ^ 2 - lam < 0 := sub_neg.mpr (lt_trans p.hc2_lt_hb2 h1)
  have hb : p.b ^ 2 - lam < 0 := sub_neg.mpr h1
  have ha : 0 < p.a ^ 2 - lam := sub_pos.mpr h2
  rw [confocalResolvent_det]
  exact inv_pos.mpr (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha hb) hc)

theorem confocalResolvent_det_neg_exterior (p : ConfocalTriaxialAxes) {lam : ℝ}
    (hlam : p.a ^ 2 < lam) : (confocalResolvent p lam).det < 0 := by
  have ha : p.a ^ 2 - lam < 0 := sub_neg.mpr hlam
  have hb : p.b ^ 2 - lam < 0 := sub_neg.mpr (lt_trans p.hb2_lt_ha2 hlam)
  have hc : p.c ^ 2 - lam < 0 :=
    sub_neg.mpr (lt_trans (lt_trans p.hc2_lt_hb2 p.hb2_lt_ha2) hlam)
  rw [confocalResolvent_det]
  exact inv_lt_zero.mpr (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hc)

/-! ## 3. Nix–Swiatecki `C¹` Stitched Three-Quadratic-Surface on `Q₄` -/

/-- Axially symmetric Nix–Swiatecki parameters matching a spheroidal end-cap
`(x² + y²)/a₁² + (z - z₀)²/c₁² = 1` to a central one-sheet hyperboloid neck
`(x² + y²)/a₂² - z²/c₂² = 1` with `C⁰` radius and `C¹` slope continuity at `z = zs`. -/
structure NixSwiateckiSeamParams where
  a1 : ℝ
  c1 : ℝ
  z0 : ℝ
  a2 : ℝ
  c2 : ℝ
  zs : ℝ
  ha1 : 0 < a1
  hc1 : 0 < c1
  ha2 : 0 < a2
  hc2 : 0 < c2
  hzs : 0 < zs
  hzs_lt : zs < z0
  hC0 : a1 ^ 2 * (1 - (zs - z0) ^ 2 / c1 ^ 2) = a2 ^ 2 * (1 + zs ^ 2 / c2 ^ 2)
  hC1 : a1 ^ 2 * (z0 - zs) / c1 ^ 2 = a2 ^ 2 * zs / c2 ^ 2

instance : Inhabited NixSwiateckiSeamParams :=
  ⟨⟨3, 6, 5, 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Concrete integer witness of a `C¹`-matched Nix–Swiatecki seam:
end-cap `(a₁, c₁, z₀) = (3, 6, 5)`, neck `(a₂, c₂) = (2, 2)`, seam `z_s = 1`,
where both squared radii equal `5` and both slopes match (`1 = 1`). -/
def sampleNixSwiateckiSeam : NixSwiateckiSeamParams :=
  ⟨3, 6, 5, 2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- End-cap spheroidal quadratic form `(x₀² + x₁²)/a₁² + (x₂ - z₀)²/c₁²`. -/
def capQuadForm (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 / s.a1 ^ 2 + x 1 ^ 2 / s.a1 ^ 2 + (x 2 - s.z0) ^ 2 / s.c1 ^ 2

/-- Central one-sheet hyperboloid neck quadratic form `(x₀² + x₁²)/a₂² - x₂²/c₂²`. -/
def neckQuadForm (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 / s.a2 ^ 2 + x 1 ^ 2 / s.a2 ^ 2 - x 2 ^ 2 / s.c2 ^ 2

/-- Outward gradient (scaled by `1/2`) of the end-cap spheroid. -/
def capNormal (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / s.a1 ^ 2, x 1 / s.a1 ^ 2, (x 2 - s.z0) / s.c1 ^ 2]

/-- Outward gradient (scaled by `1/2`) of the central hyperboloid neck. -/
def neckNormal (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / s.a2 ^ 2, x 1 / s.a2 ^ 2, -x 2 / s.c2 ^ 2]

/-- Centered coordinates `(x₀, x₁, x₂ - z₀)` for the right end-cap spheroid. -/
def capShift (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0, x 1, x 2 - s.z0]

/-- `DikinMetricWhitening` for the right spheroidal end-cap. -/
def capWhitening (s : NixSwiateckiSeamParams) : DikinMetricWhitening :=
  DikinMetricWhitening.ofTriaxial ⟨s.a1, s.a1, s.c1, s.ha1, s.ha1, s.hc1⟩

/-- Plücker–Klein embedding of the right spheroidal end-cap. -/
def capPlucker (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : Plucker6 ℂ :=
  let M := capWhitening s
  ellipsoidPlucker M.R M.L (capShift s x)

/-- Plücker–Klein embedding of the central one-sheet hyperboloid scission neck. -/
def neckPlucker (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) : Plucker6 ℂ :=
  hyperboloidPlucker (x 0 / s.a2) (x 1 / s.a2) (x 2 / s.c2) 1

theorem capWhitening_quadForm_eq (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm (capWhitening s) (capShift s x) = capQuadForm s x := by
  unfold capWhitening
  rw [triaxial_eq_whitening_quad_form]
  unfold triaxialQuadForm capQuadForm capShift
  have h2 : (![x 0, x 1, x 2 - s.z0] : Fin 3 → ℝ) 2 = x 2 - s.z0 := rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2, div_pow]

theorem nixSwiatecki_both_on_klein (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) :
    kleinQ (capPlucker s x) = 0 ∧ kleinQ (neckPlucker s x) = 0 :=
  ⟨ellipsoid_plucker_on_klein (capWhitening s) (capShift s x),
    hyperboloidPlucker_on_klein _ _ _ 1⟩

theorem cap_shell_iff_plucker_p01_zero (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) :
    capQuadForm s x = 1 ↔ (capPlucker s x).p01 = 0 := by
  unfold capPlucker
  rw [← capWhitening_quadForm_eq s x]
  simpa [capWhitening, DikinMetricWhitening.ofTriaxial] using
    ellipsoid_shell_iff_klein_p01_zero (capWhitening s) (capShift s x)

theorem neck_shell_iff_plucker_p01_zero (s : NixSwiateckiSeamParams) (x : Fin 3 → ℝ) :
    neckQuadForm s x = 1 ↔ (neckPlucker s x).p01 = 0 := by
  unfold neckPlucker
  rw [hyperboloidPlucker_p01_zero_iff_hom, ← hyperboloidAff_iff_homogeneous_one]
  unfold hyperboloidAff neckQuadForm
  simp only [div_pow]

theorem nixSwiatecki_seam_c0_and_plucker_p01_zero
    (s : NixSwiateckiSeamParams) (x0 x1 : ℝ) :
    let xs : Fin 3 → ℝ := ![x0, x1, s.zs]
    (capQuadForm s xs = 1 ↔ neckQuadForm s xs = 1) ∧
      ((capPlucker s xs).p01 = 0 ↔ (neckPlucker s xs).p01 = 0) := by
  intro xs
  have hcap_eq : capQuadForm s xs = 1 ↔
      x0 ^ 2 + x1 ^ 2 = s.a1 ^ 2 * (1 - (s.zs - s.z0) ^ 2 / s.c1 ^ 2) := by
    have h2 : (xs : Fin 3 → ℝ) 2 = s.zs := rfl
    unfold capQuadForm
    simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    have ha1 : s.a1 ^ 2 ≠ 0 := pow_ne_zero 2 s.ha1.ne'
    constructor
    · intro h
      have hm := congrArg (fun t : ℝ => s.a1 ^ 2 * t) h
      rw [mul_one, mul_add, mul_add, mul_div_cancel₀ _ ha1, mul_div_cancel₀ _ ha1] at hm
      have hring : s.a1 ^ 2 * (1 - (s.zs - s.z0) ^ 2 / s.c1 ^ 2) =
          s.a1 ^ 2 - s.a1 ^ 2 * ((s.zs - s.z0) ^ 2 / s.c1 ^ 2) := by ring
      linarith
    · intro h
      rw [show x0 ^ 2 / s.a1 ^ 2 + x1 ^ 2 / s.a1 ^ 2 = (x0 ^ 2 + x1 ^ 2) / s.a1 ^ 2 by ring, h,
        mul_div_cancel_left₀ _ ha1]
      ring
  have hneck_eq : neckQuadForm s xs = 1 ↔
      x0 ^ 2 + x1 ^ 2 = s.a2 ^ 2 * (1 + s.zs ^ 2 / s.c2 ^ 2) := by
    have h2 : (xs : Fin 3 → ℝ) 2 = s.zs := rfl
    unfold neckQuadForm
    simp only [xs, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    have ha2 : s.a2 ^ 2 ≠ 0 := pow_ne_zero 2 s.ha2.ne'
    constructor
    · intro h
      have hm := congrArg (fun t : ℝ => s.a2 ^ 2 * t) h
      rw [mul_one, mul_sub, mul_add, mul_div_cancel₀ _ ha2, mul_div_cancel₀ _ ha2] at hm
      have hring : s.a2 ^ 2 * (1 + s.zs ^ 2 / s.c2 ^ 2) =
          s.a2 ^ 2 + s.a2 ^ 2 * (s.zs ^ 2 / s.c2 ^ 2) := by ring
      linarith
    · intro h
      rw [show x0 ^ 2 / s.a2 ^ 2 + x1 ^ 2 / s.a2 ^ 2 = (x0 ^ 2 + x1 ^ 2) / s.a2 ^ 2 by ring, h,
        mul_div_cancel_left₀ _ ha2]
      ring
  have hiff : capQuadForm s xs = 1 ↔ neckQuadForm s xs = 1 := by
    rw [hcap_eq, hneck_eq, s.hC0]
  refine ⟨hiff, ?_⟩
  rw [← cap_shell_iff_plucker_p01_zero s xs, ← neck_shell_iff_plucker_p01_zero s xs]
  exact hiff

theorem nixSwiatecki_seam_c1_normal_collinear
    (s : NixSwiateckiSeamParams) (x0 x1 : ℝ) :
    let xs : Fin 3 → ℝ := ![x0, x1, s.zs]
    (s.a1 ^ 2) • capNormal s xs = (s.a2 ^ 2) • neckNormal s xs := by
  intro xs
  have ha1 : s.a1 ^ 2 ≠ 0 := pow_ne_zero 2 s.ha1.ne'
  have ha2 : s.a2 ^ 2 ≠ 0 := pow_ne_zero 2 s.ha2.ne'
  ext i
  fin_cases i
  · change s.a1 ^ 2 * (x0 / s.a1 ^ 2) = s.a2 ^ 2 * (x0 / s.a2 ^ 2)
    rw [mul_div_cancel₀ x0 ha1, mul_div_cancel₀ x0 ha2]
  · change s.a1 ^ 2 * (x1 / s.a1 ^ 2) = s.a2 ^ 2 * (x1 / s.a2 ^ 2)
    rw [mul_div_cancel₀ x1 ha1, mul_div_cancel₀ x1 ha2]
  · change s.a1 ^ 2 * ((s.zs - s.z0) / s.c1 ^ 2) = s.a2 ^ 2 * (-s.zs / s.c2 ^ 2)
    have hslope : s.a1 ^ 2 * (s.z0 - s.zs) / s.c1 ^ 2 = s.a2 ^ 2 * s.zs / s.c2 ^ 2 := s.hC1
    calc s.a1 ^ 2 * ((s.zs - s.z0) / s.c1 ^ 2)
        = -(s.a1 ^ 2 * (s.z0 - s.zs) / s.c1 ^ 2) := by ring
      _ = -(s.a2 ^ 2 * s.zs / s.c2 ^ 2) := by rw [hslope]
      _ = s.a2 ^ 2 * (-s.zs / s.c2 ^ 2) := by ring

/-- Concrete non-vacuity check on `sampleNixSwiateckiSeam`: point `(√5, 0, 1)` sits
simultaneously on both `kleinQ = 0` Plücker sections with collinear normals. -/
theorem sampleNixSwiateckiSeam_witness :
    let s := sampleNixSwiateckiSeam
    let xs : Fin 3 → ℝ := ![Real.sqrt 5, 0, 1]
    kleinQ (capPlucker s xs) = 0 ∧
      kleinQ (neckPlucker s xs) = 0 ∧
      (capPlucker s xs).p01 = 0 ∧
      (neckPlucker s xs).p01 = 0 ∧
      (s.a1 ^ 2) • capNormal s xs = (s.a2 ^ 2) • neckNormal s xs := by
  intro s xs
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcap : capQuadForm s xs = 1 := by
    unfold capQuadForm
    have h2 : (xs : Fin 3 → ℝ) 2 = 1 := rfl
    simp only [xs, s, sampleNixSwiateckiSeam, Matrix.cons_val_zero, Matrix.cons_val_one, h2, hsq5]
    norm_num
  have hneck : neckQuadForm s xs = 1 :=
    (nixSwiatecki_seam_c0_and_plucker_p01_zero s (Real.sqrt 5) 0).1.mp hcap
  exact ⟨(nixSwiatecki_both_on_klein s xs).1,
    (nixSwiatecki_both_on_klein s xs).2,
    (cap_shell_iff_plucker_p01_zero s xs).mp hcap,
    (neck_shell_iff_plucker_p01_zero s xs).mp hneck,
    nixSwiatecki_seam_c1_normal_collinear s (Real.sqrt 5) 0⟩

/-- The sampled cap and neck are distinct Plücker coordinate vectors even though both
lie on the Klein quadric and their `p01` shell and normal data agree. -/
theorem sampleNixSwiateckiSeam_plucker_points_distinct :
    let s := sampleNixSwiateckiSeam
    let xs : Fin 3 → ℝ := ![Real.sqrt 5, 0, 1]
    capPlucker s xs ≠ neckPlucker s xs := by
  intro s xs
  have hcap : (capPlucker s xs).p03 = (1 / 3 : ℂ) := by
    have hp := congrArg (fun P : Plucker6 ℂ => P.p03)
      (ellipsoid_plucker_coordinates (capWhitening s) (capShift s xs))
    have hp' : (capPlucker s xs).p03 =
        ((1 + (1 / 6 : ℝ) * ((xs 2) - 5) : ℝ) : ℂ) := by
      simpa [capPlucker, capWhitening, capShift, DikinMetricWhitening.ofTriaxial,
      triaxialWhiteningMatrix, Matrix.mulVec_diagonal, Fin.sum_univ_three,
      s, sampleNixSwiateckiSeam] using hp
    norm_num [xs] at hp'
    exact hp'
  have hneck : (neckPlucker s xs).p03 =
      (((Real.sqrt 5 / 2 + 1 / 2 : ℝ) : ℂ)) := by
    simp [neckPlucker, hyperboloidPlucker,
      InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker_p03, hyperboloidMat,
      s, xs, sampleNixSwiateckiSeam]
  intro hEq
  have hp03 := congrArg (fun P : Plucker6 ℂ => P.p03) hEq
  have hreal : (1 / 3 : ℝ) = Real.sqrt 5 / 2 + 1 / 2 := by
    have hre := congrArg Complex.re hp03
    simpa [hcap, hneck] using hre
  have hsqrt : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

/-- The seam representatives are distinct even after allowing arbitrary complex
rescaling: their shared chart coordinate `p23 = 1` forces the scale to be one. -/
theorem sampleNixSwiateckiSeam_plucker_not_scalar_multiple :
    let s := sampleNixSwiateckiSeam
    let xs : Fin 3 → ℝ := ![Real.sqrt 5, 0, 1]
    ∀ c : ℂ, Plucker6.scale c (capPlucker s xs) ≠ neckPlucker s xs := by
  intro s xs c hscale
  have hc : c = 1 := by
    have hp23 := congrArg (fun P : Plucker6 ℂ => P.p23) hscale
    simpa [Plucker6.scale, capPlucker, ellipsoidPlucker, neckPlucker, hyperboloidPlucker,
      InfoGeometry.Twistor.PluckerInfinityChart.graphPlucker_p23] using hp23
  subst c
  have hEq : capPlucker s xs = neckPlucker s xs := by
    simpa [Plucker6.scale] using hscale
  exact sampleNixSwiateckiSeam_plucker_points_distinct hEq

/-! ## 4. Trap T16 Matrix Non-Commutativity Witnesses -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem vol_nix_mat2c_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2c_noncomm_witness

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem vol_nix_mat3r_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3r_noncomm_witness

end InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker
