/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering

/-!
# Confocal 1-Parameter Plücker–Klein Quadric Pencil

Extends `InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering` by formalizing the
confocal 1-parameter family of quadratic equipotential surfaces
$$x_0^2 / (a^2 - \lambda) + x_1^2 / (b^2 - \lambda) + x_2^2 / (c^2 - \lambda) = 1$$
($0 < c < b < a$) and its parabolic limit as linear sections (`p01 = c₀`) of the
Plücker–Klein quadric `kleinQ P = 0` via `graphPlucker`, linking directly to
`AffineSlices.ellipsoidHom`, `hyperboloidHom`, `paraboloidHom`, and
`DikinMetricWhitening`.

1. **Ellipsoid regime (`λ < c²`):** constructs `confocalEllipsoidWhitening : DikinMetricWhitening`,
   proves the nested equipotential level-set equivalence `confocalQuadForm p λ x = 1 - c₀ ↔ p01 = c₀`,
   and connects to `AffineSlices.ellipsoidHom` / `ellipsoidAff`.
2. **One-sheet hyperboloid / scission-neck regime (`c² < λ < b²`):** embeds via the real
   split-(2,2) `2 × 2` matrix `hyperboloidMat` into `graphPlucker`, proving
   `det = hyperboloidHom`, `kleinQ = 0`, and `confocalQuadForm = 1 ↔ p01 = 0`.
3. **Two-sheet hyperboloid / separated-fragments regime (`b² < λ < a²`):** embeds via
   Hermitian Pauli soldering `solder (X, Y, Z, 1)` into `graphPlucker`, proving `kleinQ = 0`
   and `confocalQuadForm = 1 ↔ p01 = 0`.
4. **Paraboloid regime (`paraboloidHom` / `paraboloidAff`):** embeds via Hermitian
   Pauli soldering `solder ((Z + W) / 2, X, Y, (Z - W) / 2)` into `graphPlucker`, proving
   `det = -paraboloidHom`, `kleinQ = 0`, and `paraboloidAff ↔ p01 = 0`.
5. **Confocal orthogonality & unified pencil theorem:** proves mutual orthogonality of
   distinct confocal surfaces at every intersection point and packages the full trichotomy
   plus paraboloid limit and non-commutativity witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil

open scoped Matrix
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Projective.Quadrics.AffineSlices
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering

/-! ## 1. Confocal Triaxial Axes & Quadratic Form -/

/-- Strictly ordered positive semi-axes `0 < c < b < a` defining a confocal
1-parameter family of triaxial quadrics. -/
structure ConfocalTriaxialAxes where
  a : ℝ
  b : ℝ
  c : ℝ
  hc : 0 < c
  hcb : c < b
  hba : b < a

instance : Inhabited ConfocalTriaxialAxes :=
  ⟨⟨3, 2, 1, by norm_num, by norm_num, by norm_num⟩⟩

/-- Concrete witness of strictly ordered confocal triaxial semi-axes `(3, 2, 1)`. -/
def sampleConfocalAxes : ConfocalTriaxialAxes :=
  ⟨3, 2, 1, by norm_num, by norm_num, by norm_num⟩

theorem ConfocalTriaxialAxes.hb (p : ConfocalTriaxialAxes) : 0 < p.b :=
  lt_trans p.hc p.hcb

theorem ConfocalTriaxialAxes.ha (p : ConfocalTriaxialAxes) : 0 < p.a :=
  lt_trans p.hb p.hba

theorem ConfocalTriaxialAxes.hc2_lt_hb2 (p : ConfocalTriaxialAxes) : p.c ^ 2 < p.b ^ 2 := by
  nlinarith [p.hc, p.hcb]

theorem ConfocalTriaxialAxes.hb2_lt_ha2 (p : ConfocalTriaxialAxes) : p.b ^ 2 < p.a ^ 2 := by
  nlinarith [p.hb, p.hba]

/-- Confocal 1-parameter quadratic form
`x₀² / (a² - λ) + x₁² / (b² - λ) + x₂² / (c² - λ)`. -/
def confocalQuadForm (p : ConfocalTriaxialAxes) (lam : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  x 0 ^ 2 / (p.a ^ 2 - lam) + x 1 ^ 2 / (p.b ^ 2 - lam) + x 2 ^ 2 / (p.c ^ 2 - lam)

/-- Outward gradient (scaled by `1/2`) of `confocalQuadForm p lam` at `x`. -/
def confocalNormal (p : ConfocalTriaxialAxes) (lam : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 / (p.a ^ 2 - lam), x 1 / (p.b ^ 2 - lam), x 2 / (p.c ^ 2 - lam)]

/-! ## 2. Ellipsoid Regime (`λ < c²`) via `DikinMetricWhitening` -/

/-- `DikinMetricWhitening` (`R = 1`) for the confocal ellipsoid regime `λ < c²`. -/
def confocalEllipsoidWhitening (p : ConfocalTriaxialAxes) (lam : ℝ)
    (hlam : lam < p.c ^ 2) : DikinMetricWhitening where
  R := 1
  hR := zero_lt_one
  L := Matrix.diagonal
    ![1 / Real.sqrt (p.a ^ 2 - lam),
      1 / Real.sqrt (p.b ^ 2 - lam),
      1 / Real.sqrt (p.c ^ 2 - lam)]
  hL := by
    have hc_pos : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
    have hb_pos : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
    have ha_pos : 0 < p.a ^ 2 - lam :=
      sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    refine IsUnit.mk0 _ ?_
    have h0 : 1 / Real.sqrt (p.a ^ 2 - lam) ≠ 0 :=
      div_ne_zero one_ne_zero (Real.sqrt_pos.mpr ha_pos).ne'
    have h1 : 1 / Real.sqrt (p.b ^ 2 - lam) ≠ 0 :=
      div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hb_pos).ne'
    have h2 : 1 / Real.sqrt (p.c ^ 2 - lam) ≠ 0 :=
      div_ne_zero one_ne_zero (Real.sqrt_pos.mpr hc_pos).ne'
    exact mul_ne_zero (mul_ne_zero h0 h1) h2

/-- Normalized ellipsoid coordinates `(x₀ / √(a² - λ), x₁ / √(b² - λ), x₂ / √(c² - λ))`. -/
def confocalEllipsoidCoords (p : ConfocalTriaxialAxes) (lam : ℝ) (x : Fin 3 → ℝ) :
    ℝ × ℝ × ℝ :=
  (x 0 / Real.sqrt (p.a ^ 2 - lam),
   x 1 / Real.sqrt (p.b ^ 2 - lam),
   x 2 / Real.sqrt (p.c ^ 2 - lam))

theorem confocalEllipsoid_quadForm_eq
    (p : ConfocalTriaxialAxes) (lam : ℝ) (hlam : lam < p.c ^ 2) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm (confocalEllipsoidWhitening p lam hlam) x =
      confocalQuadForm p lam x := by
  have hc_pos : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hb_pos : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have ha_pos : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  rw [ellipsoid_quad_form_eq_whitened_norm_sq]
  have h2 :
      (![1 / Real.sqrt (p.a ^ 2 - lam),
          1 / Real.sqrt (p.b ^ 2 - lam),
          1 / Real.sqrt (p.c ^ 2 - lam)] : Fin 3 → ℝ) 2 =
        1 / Real.sqrt (p.c ^ 2 - lam) := rfl
  simp only [confocalEllipsoidWhitening, Matrix.mulVec_diagonal, dotProduct,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  unfold confocalQuadForm
  have hsqa : Real.sqrt (p.a ^ 2 - lam) ^ 2 = p.a ^ 2 - lam := Real.sq_sqrt ha_pos.le
  have hsqb : Real.sqrt (p.b ^ 2 - lam) ^ 2 = p.b ^ 2 - lam := Real.sq_sqrt hb_pos.le
  have hsqc : Real.sqrt (p.c ^ 2 - lam) ^ 2 = p.c ^ 2 - lam := Real.sq_sqrt hc_pos.le
  have hmul : ∀ (s r : ℝ), (1 / s * r) * (1 / s * r) = r ^ 2 / s ^ 2 := by
    intro s r; ring
  rw [hmul, hmul, hmul, hsqa, hsqb, hsqc]

theorem confocalEllipsoid_plucker_on_klein
    (p : ConfocalTriaxialAxes) (lam : ℝ) (hlam : lam < p.c ^ 2) (x : Fin 3 → ℝ) :
    let M := confocalEllipsoidWhitening p lam hlam
    kleinQ (ellipsoidPlucker M.R M.L x) = 0 :=
  ellipsoid_plucker_on_klein (confocalEllipsoidWhitening p lam hlam) x

theorem confocalEllipsoid_iff_plucker_p01_zero
    (p : ConfocalTriaxialAxes) (lam : ℝ) (hlam : lam < p.c ^ 2) (x : Fin 3 → ℝ) :
    let M := confocalEllipsoidWhitening p lam hlam
    confocalQuadForm p lam x = 1 ↔ (ellipsoidPlucker M.R M.L x).p01 = 0 := by
  dsimp only
  rw [← confocalEllipsoid_quadForm_eq p lam hlam x]
  simpa [confocalEllipsoidWhitening] using
    ellipsoid_shell_iff_klein_p01_zero (confocalEllipsoidWhitening p lam hlam) x

theorem confocalEllipsoid_levelSet_iff_p01
    (p : ConfocalTriaxialAxes) (lam : ℝ) (hlam : lam < p.c ^ 2)
    (c0 : ℝ) (x : Fin 3 → ℝ) :
    let M := confocalEllipsoidWhitening p lam hlam
    confocalQuadForm p lam x = 1 - c0 ↔
      (ellipsoidPlucker M.R M.L x).p01 = (c0 : ℂ) := by
  dsimp only
  rw [ellipsoid_plucker_coordinates]
  dsimp only
  rw [confocalEllipsoid_quadForm_eq p lam hlam x]
  change confocalQuadForm p lam x = 1 - c0 ↔
    (((1 : ℝ) ^ 2 - confocalQuadForm p lam x : ℝ) : ℂ) = (c0 : ℂ)
  rw [Complex.ofReal_inj]
  constructor
  · intro h
    linarith
  · intro h
    linarith

theorem confocalEllipsoid_iff_ellipsoidHom
    (p : ConfocalTriaxialAxes) (lam : ℝ) (hlam : lam < p.c ^ 2) (x : Fin 3 → ℝ) :
    let (X, Y, Z) := confocalEllipsoidCoords p lam x
    confocalQuadForm p lam x = 1 ↔
      ellipsoidAff X Y Z ∧ ellipsoidHom ⟨X, Y, Z, 1⟩ = 0 := by
  have hc_pos : 0 < p.c ^ 2 - lam := sub_pos.mpr hlam
  have hb_pos : 0 < p.b ^ 2 - lam := sub_pos.mpr (lt_trans hlam p.hc2_lt_hb2)
  have ha_pos : 0 < p.a ^ 2 - lam :=
    sub_pos.mpr (lt_trans (lt_trans hlam p.hc2_lt_hb2) p.hb2_lt_ha2)
  dsimp only [confocalEllipsoidCoords]
  have hsum :
      (x 0 / Real.sqrt (p.a ^ 2 - lam)) ^ 2 +
        (x 1 / Real.sqrt (p.b ^ 2 - lam)) ^ 2 +
        (x 2 / Real.sqrt (p.c ^ 2 - lam)) ^ 2 =
      confocalQuadForm p lam x := by
    unfold confocalQuadForm
    rw [div_pow, div_pow, div_pow,
      Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le, Real.sq_sqrt hc_pos.le]
  rw [← ellipsoidAff_iff_homogeneous_one]
  unfold ellipsoidAff
  rw [hsum]
  exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

/-- The `λ = 0` confocal ellipsoid whitening coincides with `DikinMetricWhitening.ofTriaxial`. -/
theorem confocalEllipsoidWhitening_zero_quadForm
    (p : ConfocalTriaxialAxes) (x : Fin 3 → ℝ) :
    ellipsoidQuadForm (confocalEllipsoidWhitening p 0 (pow_pos p.hc 2)) x =
      triaxialQuadForm ⟨p.a, p.b, p.c, p.ha, p.hb, p.hc⟩ x := by
  rw [confocalEllipsoid_quadForm_eq]
  unfold confocalQuadForm triaxialQuadForm
  simp only [sub_zero, div_pow]

/-! ## 3. One-Sheet Hyperboloid / Scission-Neck Regime (`c² < λ < b²`) -/

/-- Split-signature `(2, 2)` `2 × 2` matrix whose determinant is `hyperboloidHom ⟨X, Y, Z, W⟩`. -/
def hyperboloidMat (X Y Z W : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((X + Z : ℝ) : ℂ), ((W - Y : ℝ) : ℂ);
     ((W + Y : ℝ) : ℂ), ((X - Z : ℝ) : ℂ)]

/-- Finite-chart Plücker–Klein coordinates of `hyperboloidMat`. -/
def hyperboloidPlucker (X Y Z W : ℝ) : Plucker6 ℂ :=
  graphPlucker (hyperboloidMat X Y Z W)

theorem hyperboloidMat_det_eq_hom (X Y Z W : ℝ) :
    (hyperboloidMat X Y Z W).det =
      ((hyperboloidHom (⟨X, Y, Z, W⟩ : HomPoint4 ℝ) : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  unfold hyperboloidMat hyperboloidHom
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

theorem hyperboloidPlucker_on_klein (X Y Z W : ℝ) :
    kleinQ (hyperboloidPlucker X Y Z W) = 0 :=
  kleinQ_graphPlucker _

theorem hyperboloidPlucker_p01_zero_iff_hom (X Y Z W : ℝ) :
    (hyperboloidPlucker X Y Z W).p01 = 0 ↔ hyperboloidHom ⟨X, Y, Z, W⟩ = 0 := by
  unfold hyperboloidPlucker
  rw [graphPlucker_p01, hyperboloidMat_det_eq_hom, Complex.ofReal_eq_zero]

theorem hyperboloidPlucker_p01_eq_level (X Y Z W c0 : ℝ) :
    (hyperboloidPlucker X Y Z W).p01 = (c0 : ℂ) ↔
      hyperboloidHom ⟨X, Y, Z, W⟩ = c0 := by
  unfold hyperboloidPlucker
  rw [graphPlucker_p01, hyperboloidMat_det_eq_hom, Complex.ofReal_inj]

/-- Normalized one-sheet hyperboloid coordinates for `c² < λ < b²`. -/
def confocalHyperboloid1Coords (p : ConfocalTriaxialAxes) (lam : ℝ) (x : Fin 3 → ℝ) :
    ℝ × ℝ × ℝ :=
  (x 0 / Real.sqrt (p.a ^ 2 - lam),
   x 1 / Real.sqrt (p.b ^ 2 - lam),
   x 2 / Real.sqrt (lam - p.c ^ 2))

theorem confocalHyperboloid1_iff_plucker_and_hom
    (p : ConfocalTriaxialAxes) (lam : ℝ)
    (h1 : p.c ^ 2 < lam) (h2 : lam < p.b ^ 2) (x : Fin 3 → ℝ) :
    let (X, Y, Z) := confocalHyperboloid1Coords p lam x
    confocalQuadForm p lam x = 1 ↔
      hyperboloidAff X Y Z ∧
        hyperboloidHom ⟨X, Y, Z, 1⟩ = 0 ∧
        (hyperboloidPlucker X Y Z 1).p01 = 0 := by
  have hc_pos : 0 < lam - p.c ^ 2 := sub_pos.mpr h1
  have hb_pos : 0 < p.b ^ 2 - lam := sub_pos.mpr h2
  have ha_pos : 0 < p.a ^ 2 - lam := sub_pos.mpr (lt_trans h2 p.hb2_lt_ha2)
  dsimp only [confocalHyperboloid1Coords]
  have heq :
      (x 0 / Real.sqrt (p.a ^ 2 - lam)) ^ 2 +
        (x 1 / Real.sqrt (p.b ^ 2 - lam)) ^ 2 -
        (x 2 / Real.sqrt (lam - p.c ^ 2)) ^ 2 =
      confocalQuadForm p lam x := by
    unfold confocalQuadForm
    rw [div_pow, div_pow, div_pow,
      Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le, Real.sq_sqrt hc_pos.le]
    have hneg : p.c ^ 2 - lam = -(lam - p.c ^ 2) := by ring
    rw [hneg, div_neg]
    ring
  rw [hyperboloidPlucker_p01_zero_iff_hom, ← hyperboloidAff_iff_homogeneous_one]
  unfold hyperboloidAff
  rw [heq]
  exact ⟨fun h => ⟨h, h, h⟩, fun h => h.1⟩

/-! ## 4. Two-Sheet Hyperboloid / Separated-Fragments Regime (`b² < λ < a²`) -/

/-- Normalized two-sheet hyperboloid coordinates for `b² < λ < a²`. -/
def confocalHyperboloid2Coords (p : ConfocalTriaxialAxes) (lam : ℝ) (x : Fin 3 → ℝ) :
    ℝ × ℝ × ℝ :=
  (x 0 / Real.sqrt (p.a ^ 2 - lam),
   x 1 / Real.sqrt (lam - p.b ^ 2),
   x 2 / Real.sqrt (lam - p.c ^ 2))

/-- Hermitian Pauli-soldered `2 × 2` matrix for the two-sheet hyperboloid regime,
whose determinant is `X² - Y² - Z² - 1`. -/
def hyperboloid2Solder (X Y Z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  solder ((X : ℂ), (Y : ℂ), (Z : ℂ), (1 : ℂ))

/-- Finite-chart Plücker–Klein coordinates of `hyperboloid2Solder`. -/
def hyperboloid2Plucker (X Y Z : ℝ) : Plucker6 ℂ :=
  graphPlucker (hyperboloid2Solder X Y Z)

theorem hyperboloid2Solder_isHermitian (X Y Z : ℝ) :
    (hyperboloid2Solder X Y Z)ᴴ = hyperboloid2Solder X Y Z :=
  solder_hermitian X Y Z 1

theorem hyperboloid2Solder_det_eq (X Y Z : ℝ) :
    (hyperboloid2Solder X Y Z).det = ((X ^ 2 - Y ^ 2 - Z ^ 2 - 1 : ℝ) : ℂ) := by
  unfold hyperboloid2Solder
  rw [casimir_as_determinant]
  push_cast
  ring

theorem hyperboloid2Plucker_on_klein (X Y Z : ℝ) :
    kleinQ (hyperboloid2Plucker X Y Z) = 0 :=
  kleinQ_graphPlucker _

theorem confocalHyperboloid2_iff_plucker_p01_zero
    (p : ConfocalTriaxialAxes) (lam : ℝ)
    (h1 : p.b ^ 2 < lam) (h2 : lam < p.a ^ 2) (x : Fin 3 → ℝ) :
    let (X, Y, Z) := confocalHyperboloid2Coords p lam x
    confocalQuadForm p lam x = 1 ↔ (hyperboloid2Plucker X Y Z).p01 = 0 := by
  have hc_pos : 0 < lam - p.c ^ 2 := sub_pos.mpr (lt_trans p.hc2_lt_hb2 h1)
  have hb_pos : 0 < lam - p.b ^ 2 := sub_pos.mpr h1
  have ha_pos : 0 < p.a ^ 2 - lam := sub_pos.mpr h2
  dsimp only [confocalHyperboloid2Coords]
  unfold hyperboloid2Plucker
  rw [graphPlucker_p01, hyperboloid2Solder_det_eq, Complex.ofReal_eq_zero]
  have heq :
      (x 0 / Real.sqrt (p.a ^ 2 - lam)) ^ 2 -
        (x 1 / Real.sqrt (lam - p.b ^ 2)) ^ 2 -
        (x 2 / Real.sqrt (lam - p.c ^ 2)) ^ 2 =
      confocalQuadForm p lam x := by
    unfold confocalQuadForm
    rw [div_pow, div_pow, div_pow,
      Real.sq_sqrt ha_pos.le, Real.sq_sqrt hb_pos.le, Real.sq_sqrt hc_pos.le]
    have hnb : p.b ^ 2 - lam = -(lam - p.b ^ 2) := by ring
    have hnc : p.c ^ 2 - lam = -(lam - p.c ^ 2) := by ring
    rw [hnb, hnc, div_neg, div_neg]
    ring
  rw [heq, sub_eq_zero]

/-! ## 5. Paraboloid Regime (`paraboloidHom` & `paraboloidAff`) -/

/-- Hermitian Pauli-soldered `2 × 2` matrix `solder ((Z + W) / 2, X, Y, (Z - W) / 2)`
whose determinant is `-paraboloidHom ⟨X, Y, Z, W⟩`. -/
def paraboloidMat (X Y Z W : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  solder ((((Z + W) / 2 : ℝ) : ℂ), (X : ℂ), (Y : ℂ), (((Z - W) / 2 : ℝ) : ℂ))

/-- Finite-chart Plücker–Klein coordinates of `paraboloidMat`. -/
def paraboloidPlucker (X Y Z W : ℝ) : Plucker6 ℂ :=
  graphPlucker (paraboloidMat X Y Z W)

theorem paraboloidMat_isHermitian (X Y Z W : ℝ) :
    (paraboloidMat X Y Z W)ᴴ = paraboloidMat X Y Z W :=
  solder_hermitian ((Z + W) / 2) X Y ((Z - W) / 2)

theorem paraboloidMat_det_eq_neg_hom (X Y Z W : ℝ) :
    (paraboloidMat X Y Z W).det =
      -((paraboloidHom (⟨X, Y, Z, W⟩ : HomPoint4 ℝ) : ℝ) : ℂ) := by
  unfold paraboloidMat paraboloidHom
  rw [casimir_as_determinant]
  push_cast
  ring

theorem paraboloidPlucker_on_klein (X Y Z W : ℝ) :
    kleinQ (paraboloidPlucker X Y Z W) = 0 :=
  kleinQ_graphPlucker _

theorem paraboloidPlucker_p01_zero_iff_hom (X Y Z W : ℝ) :
    (paraboloidPlucker X Y Z W).p01 = 0 ↔ paraboloidHom ⟨X, Y, Z, W⟩ = 0 := by
  unfold paraboloidPlucker
  rw [graphPlucker_p01, paraboloidMat_det_eq_neg_hom, neg_eq_zero, Complex.ofReal_eq_zero]

theorem paraboloidAff_iff_plucker_p01_zero (X Y Z : ℝ) :
    paraboloidAff X Y Z ↔ (paraboloidPlucker X Y Z 1).p01 = 0 := by
  rw [paraboloidPlucker_p01_zero_iff_hom, ← paraboloidAff_iff_homogeneous_one]

/-- Homogeneity of `paraboloidPlucker.p01` under projective scaling `HomPoint4.scale`. -/
theorem paraboloidPlucker_p01_scale (l X Y Z W : ℝ) :
    (paraboloidPlucker (l * X) (l * Y) (l * Z) (l * W)).p01 =
      (l ^ 2 : ℂ) * (paraboloidPlucker X Y Z W).p01 := by
  unfold paraboloidPlucker
  rw [graphPlucker_p01, graphPlucker_p01, paraboloidMat_det_eq_neg_hom,
    paraboloidMat_det_eq_neg_hom]
  have hs := paraboloidHom_scale l ⟨X, Y, Z, W⟩
  unfold HomPoint4.scale at hs
  rw [hs]
  push_cast
  ring

/-! ## 6. Confocal Mutual Orthogonality -/

/-- Any two distinct confocal quadrics `confocalQuadForm p lam₁ x = 1` and
`confocalQuadForm p lam₂ x = 1` meet orthogonally (`confocalNormal` dot product is `0`). -/
theorem confocal_normals_orthogonal
    (p : ConfocalTriaxialAxes) (lam1 lam2 : ℝ) (x : Fin 3 → ℝ)
    (hne : lam1 ≠ lam2)
    (ha1 : p.a ^ 2 - lam1 ≠ 0) (hb1 : p.b ^ 2 - lam1 ≠ 0) (hc1 : p.c ^ 2 - lam1 ≠ 0)
    (ha2 : p.a ^ 2 - lam2 ≠ 0) (hb2 : p.b ^ 2 - lam2 ≠ 0) (hc2 : p.c ^ 2 - lam2 ≠ 0)
    (h1 : confocalQuadForm p lam1 x = 1) (h2 : confocalQuadForm p lam2 x = 1) :
    dotProduct (confocalNormal p lam1 x) (confocalNormal p lam2 x) = 0 := by
  have hdiff : confocalQuadForm p lam1 x - confocalQuadForm p lam2 x = 0 := by
    rw [h1, h2, sub_self]
  have hfac :
      confocalQuadForm p lam1 x - confocalQuadForm p lam2 x =
        (lam1 - lam2) * dotProduct (confocalNormal p lam1 x) (confocalNormal p lam2 x) := by
    have h2n :
        (![x 0 / (p.a ^ 2 - lam1), x 1 / (p.b ^ 2 - lam1), x 2 / (p.c ^ 2 - lam1)] :
          Fin 3 → ℝ) 2 = x 2 / (p.c ^ 2 - lam1) := rfl
    have h2n' :
        (![x 0 / (p.a ^ 2 - lam2), x 1 / (p.b ^ 2 - lam2), x 2 / (p.c ^ 2 - lam2)] :
          Fin 3 → ℝ) 2 = x 2 / (p.c ^ 2 - lam2) := rfl
    unfold confocalQuadForm confocalNormal
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      h2n, h2n']
    field_simp [ha1, hb1, hc1, ha2, hb2, hc2]
    ring
  rw [hfac] at hdiff
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)

/-! ## 7. Unified Confocal Plücker Pencil & T16 Witnesses -/

/-- Unified theorem packaging the three confocal regimes (ellipsoid, one-sheet hyperboloid,
two-sheet hyperboloid) and the paraboloid limit as `kleinQ = 0` Plücker sections whose
`p01 = 0` condition reproduces each quadric equation and `AffineSlices` homogeneous form. -/
theorem confocal_plucker_pencil_trichotomy_and_paraboloid
    (p : ConfocalTriaxialAxes) (x : Fin 3 → ℝ) :
    (∀ (lam : ℝ) (hlam : lam < p.c ^ 2),
      let M := confocalEllipsoidWhitening p lam hlam
      let (X, Y, Z) := confocalEllipsoidCoords p lam x
      kleinQ (ellipsoidPlucker M.R M.L x) = 0 ∧
        (confocalQuadForm p lam x = 1 ↔ (ellipsoidPlucker M.R M.L x).p01 = 0) ∧
        (confocalQuadForm p lam x = 1 ↔ ellipsoidHom ⟨X, Y, Z, 1⟩ = 0)) ∧
    (∀ (lam : ℝ), p.c ^ 2 < lam → lam < p.b ^ 2 →
      let (X, Y, Z) := confocalHyperboloid1Coords p lam x
      kleinQ (hyperboloidPlucker X Y Z 1) = 0 ∧
        (confocalQuadForm p lam x = 1 ↔ (hyperboloidPlucker X Y Z 1).p01 = 0) ∧
        (confocalQuadForm p lam x = 1 ↔ hyperboloidHom ⟨X, Y, Z, 1⟩ = 0)) ∧
    (∀ (lam : ℝ), p.b ^ 2 < lam → lam < p.a ^ 2 →
      let (X, Y, Z) := confocalHyperboloid2Coords p lam x
      kleinQ (hyperboloid2Plucker X Y Z) = 0 ∧
        (confocalQuadForm p lam x = 1 ↔ (hyperboloid2Plucker X Y Z).p01 = 0)) ∧
    (kleinQ (paraboloidPlucker (x 0) (x 1) (x 2) 1) = 0 ∧
      (paraboloidAff (x 0) (x 1) (x 2) ↔
        (paraboloidPlucker (x 0) (x 1) (x 2) 1).p01 = 0) ∧
      (paraboloidHom ⟨x 0, x 1, x 2, 1⟩ = 0 ↔
        (paraboloidPlucker (x 0) (x 1) (x 2) 1).p01 = 0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro lam hlam
    refine ⟨confocalEllipsoid_plucker_on_klein p lam hlam x,
      confocalEllipsoid_iff_plucker_p01_zero p lam hlam x, ?_⟩
    have hh := confocalEllipsoid_iff_ellipsoidHom p lam hlam x
    dsimp only [confocalEllipsoidCoords] at hh ⊢
    exact ⟨fun h => (hh.mp h).2, fun h => hh.mpr ⟨(ellipsoidAff_iff_homogeneous_one _ _ _).mpr h, h⟩⟩
  · intro lam h1 h2
    have hh := confocalHyperboloid1_iff_plucker_and_hom p lam h1 h2 x
    dsimp only [confocalHyperboloid1Coords] at hh ⊢
    refine ⟨hyperboloidPlucker_on_klein _ _ _ 1, ?_, ?_⟩
    · exact ⟨fun h => (hh.mp h).2.2,
        fun h => by
          have hhom := (hyperboloidPlucker_p01_zero_iff_hom _ _ _ 1).mp h
          exact hh.mpr ⟨(hyperboloidAff_iff_homogeneous_one _ _ _).mpr hhom, hhom, h⟩⟩
    · exact ⟨fun h => (hh.mp h).2.1,
        fun h => hh.mpr ⟨(hyperboloidAff_iff_homogeneous_one _ _ _).mpr h, h,
          (hyperboloidPlucker_p01_zero_iff_hom _ _ _ 1).mpr h⟩⟩
  · intro lam h1 h2
    exact ⟨hyperboloid2Plucker_on_klein _ _ _,
      confocalHyperboloid2_iff_plucker_p01_zero p lam h1 h2 x⟩
  · exact ⟨paraboloidPlucker_on_klein (x 0) (x 1) (x 2) 1,
      paraboloidAff_iff_plucker_p01_zero (x 0) (x 1) (x 2),
      (paraboloidPlucker_p01_zero_iff_hom (x 0) (x 1) (x 2) 1).symm⟩

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem pencil_mat2c_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2c_noncomm_witness

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem pencil_mat3r_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3r_noncomm_witness

end InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil
