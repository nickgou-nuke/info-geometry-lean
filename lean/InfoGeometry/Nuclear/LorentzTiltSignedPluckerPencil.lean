/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker
import InfoGeometry.Projective.Quadrics.AffineSlices

/-!
# Lorentz-Tilted Linear Plücker Pencil, Signed `Q₄(ℂ)` Soldering & Chart Inversion

Extends `InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker` with:

1. **Purely real Lorentz-tilted linear Plücker pencil on `Herm₂(ℂ)` (`p23 = 1`):**
   keeps `L : Matrix (Fin 3) (Fin 3) ℝ` fixed and real while tilting the trace hyperplane
   `(p03 - p12) - α * (p13 - p02) = 2 * R * p23` (`x⁰ = R + α * (L *ᵥ x) 0`), unifying
   triaxial ellipsoids (`|α| < 1`), elliptic paraboloids (`|α| = 1`, pole-free at `p23 = 1`),
   and one-sheet / scission-cone / two-sheet hyperboloids (`|α| > 1`) along the same axis `u₀`.
   Also proves the `2 × 2` Cayley–Hamilton identity linking smooth null shells (Drazin index 1)
   to the Hermitian cone vertex `X = 0` (`Tr = det = 0`).
2. **Sylvester-inertia `AxisSign` signed soldering on `Q₄(ℂ)`:**
   encodes arbitrary signatures `(ε₀, ε₁, ε₂) ∈ {+1, 0, -1}³` via complex phase factors
   `φ(+1) = 1, φ(0) = 0, φ(-1) = i` without negative square roots, reproducing
   `confocalQuadForm p λ x` for every non-focal `λ`.
3. **Real slices `(1,3)/(2,2)/(4,0)`, projective chart inversion `X ↦ X⁻¹`, and
   Nix–Swiatecki difference equation & `HasDerivAt` slope theorems.**
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Nuclear.LorentzTiltSignedPluckerPencil

open scoped Matrix
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
open InfoGeometry.Nuclear.ConfocalPluckerQuadricPencil
open InfoGeometry.Nuclear.ConfocalVolumeNixSwiateckiPlucker
open InfoGeometry.Projective.Quadrics.AffineSlices

/-! ## 1. Purely Real Lorentz-Tilted Linear Plücker Pencil on `Herm₂(ℂ)` -/

/-- Purely real Lorentz-tilted Hermitian soldering inside `Herm₂(ℂ)` (`p23 = 1`).
Tilting `x⁰ = R + α * (L *ᵥ x) 0` unifies ellipsoids (`|α| < 1`), elliptic paraboloids
(`|α| = 1`), and one-sheet / cone / two-sheet hyperboloids (`|α| > 1`) along axis `u₀`. -/
def lorentzTiltHermitian (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let u := L *ᵥ x
  let x0 := R + α * u 0
  !![((x0 + u 2 : ℝ) : ℂ), (u 0 : ℂ) - Complex.I * (u 1 : ℂ);
     (u 0 : ℂ) + Complex.I * (u 1 : ℂ), ((x0 - u 2 : ℝ) : ℂ)]

/-- Finite-chart Plücker–Klein coordinates of `lorentzTiltHermitian`. -/
def lorentzTiltPlucker (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    Plucker6 ℂ :=
  graphPlucker (lorentzTiltHermitian R α L x)

theorem lorentzTiltHermitian_isHermitian (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    (lorentzTiltHermitian R α L x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzTiltHermitian, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem lorentzTiltPlucker_on_klein (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    kleinQ (lorentzTiltPlucker R α L x) = 0 :=
  kleinQ_graphPlucker _

private theorem hyperplane_scalar_eq (R α u0 u1 u2 : ℝ) :
    (((R + α * u0 + u2 : ℝ) : ℂ) - -((R + α * u0 - u2 : ℝ) : ℂ)) -
      (α : ℂ) * (((u0 : ℂ) + Complex.I * (u1 : ℂ)) - -((u0 : ℂ) - Complex.I * (u1 : ℂ))) =
    2 * (R : ℂ) * 1 := by
  push_cast
  ring

theorem lorentzTiltPlucker_linear_hyperplane (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    let P := lorentzTiltPlucker R α L x
    (P.p03 - P.p12) - (α : ℂ) * (P.p13 - P.p02) = 2 * (R : ℂ) * P.p23 ∧ P.p23 = 1 := by
  intro P
  refine ⟨?_, graphPlucker_p23 _⟩
  dsimp [P, lorentzTiltPlucker]
  rw [graphPlucker_coordinates]
  simp only [lorentzTiltHermitian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hyperplane_scalar_eq R α ((L *ᵥ x) 0) ((L *ᵥ x) 1) ((L *ᵥ x) 2)

theorem det_lorentzTiltHermitian (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (lorentzTiltHermitian R α L x).det =
      ((R ^ 2 + 2 * α * R * (L *ᵥ x) 0
        - (1 - α ^ 2) * (L *ᵥ x) 0 ^ 2
        - (L *ᵥ x) 1 ^ 2 - (L *ᵥ x) 2 ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [lorentzTiltHermitian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination ((L *ᵥ x) 1 : ℂ) ^ 2 * Complex.I_sq

/-! ## 1a. A single real residual and the existing homogeneous quadric charts

The following charts are pointwise maps into the repository's `HomPoint4`
carrier. Their zero-set identities do not assert global surjectivity; that
would additionally require hypotheses on `L`.
-/

/-- Real residual `c₀ - det(lorentzTiltHermitian)`, with signs arranged as a quadratic form. -/
def lorentzTiltQuadric (R α c0 : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) : ℝ :=
  let u := L *ᵥ x
  (1 - α ^ 2) * (u 0) ^ 2 - 2 * α * R * (u 0) + (u 1) ^ 2 + (u 2) ^ 2 - (R ^ 2 - c0)

/-- The master residual is exactly `c₀ - det(X)` on the real Hermitian soldering slice. -/
theorem lorentzTiltQuadric_eq_level_residual (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    lorentzTiltQuadric R α c0 L x =
      ((c0 : ℂ) - (lorentzTiltHermitian R α L x).det).re := by
  rw [det_lorentzTiltHermitian]
  simp only [Complex.sub_re, Complex.ofReal_re]
  unfold lorentzTiltQuadric
  dsimp only
  ring

/-- The first Plücker hyperplane, encoding the Lorentz tilt. -/
def tiltHyperplane (R α : ℝ) (P : Plucker6 ℂ) : Prop :=
  (P.p03 - P.p12) - (α : ℂ) * (P.p13 - P.p02) = 2 * (R : ℂ) * P.p23

/-- The second Plücker hyperplane, encoding the determinant level. -/
def levelHyperplane (c0 : ℝ) (P : Plucker6 ℂ) : Prop :=
  P.p01 = (c0 : ℂ) * P.p23

/-- The soldered Plücker point lies on the tilt hyperplane and has `p₂₃ = 1`. -/
theorem lorentzTiltPlucker_tilt_hyperplane (R α : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    tiltHyperplane R α (lorentzTiltPlucker R α L x) ∧
      (lorentzTiltPlucker R α L x).p23 = 1 := by
  have h := lorentzTiltPlucker_linear_hyperplane R α L x
  exact ⟨by simpa [tiltHyperplane] using h.1, h.2⟩

/-- The determinant-level hyperplane is precisely the zero set of the real residual. -/
theorem lorentzTiltPlucker_level_iff_quadric (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    levelHyperplane c0 (lorentzTiltPlucker R α L x) ↔
      lorentzTiltQuadric R α c0 L x = 0 := by
  have hp23 := (lorentzTiltPlucker_tilt_hyperplane R α L x).2
  have hdet :
      (lorentzTiltPlucker R α L x).p01 =
        (((R ^ 2 + 2 * α * R * (L *ᵥ x) 0 - (1 - α ^ 2) * (L *ᵥ x) 0 ^ 2
          - (L *ᵥ x) 1 ^ 2 - (L *ᵥ x) 2 ^ 2 : ℝ) : ℂ)) := by
    unfold lorentzTiltPlucker
    rw [graphPlucker_p01, det_lorentzTiltHermitian]
  constructor
  · intro h
    have hlevel : (lorentzTiltPlucker R α L x).p01 = (c0 : ℂ) := by
      simpa [levelHyperplane, hp23] using h
    rw [hdet, Complex.ofReal_inj] at hlevel
    unfold lorentzTiltQuadric
    dsimp only
    calc
      (1 - α ^ 2) * (L *ᵥ x) 0 ^ 2 - 2 * α * R * (L *ᵥ x) 0 +
          (L *ᵥ x) 1 ^ 2 + (L *ᵥ x) 2 ^ 2 - (R ^ 2 - c0) =
        c0 - (R ^ 2 + 2 * α * R * (L *ᵥ x) 0 -
          (1 - α ^ 2) * (L *ᵥ x) 0 ^ 2 - (L *ᵥ x) 1 ^ 2 - (L *ᵥ x) 2 ^ 2) := by
          simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
          abel
      _ = 0 := sub_eq_zero.mpr hlevel.symm
  · intro h
    have hreal : R ^ 2 + 2 * α * R * (L *ᵥ x) 0
        - (1 - α ^ 2) * (L *ᵥ x) 0 ^ 2 - (L *ᵥ x) 1 ^ 2 - (L *ᵥ x) 2 ^ 2 = c0 := by
      unfold lorentzTiltQuadric at h
      dsimp only at h
      apply sub_eq_zero.mp
      calc
        (R ^ 2 + 2 * α * R * (L *ᵥ x) 0 -
          (1 - α ^ 2) * (L *ᵥ x) 0 ^ 2 - (L *ᵥ x) 1 ^ 2 - (L *ᵥ x) 2 ^ 2) - c0 =
            -((1 - α ^ 2) * (L *ᵥ x) 0 ^ 2 - 2 * α * R * (L *ᵥ x) 0 +
              (L *ᵥ x) 1 ^ 2 + (L *ᵥ x) 2 ^ 2 - (R ^ 2 - c0)) := by
            simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
            abel
        _ = 0 := by rw [h, neg_zero]
    have hlevel : (lorentzTiltPlucker R α L x).p01 = (c0 : ℂ) := by
      rw [hdet, Complex.ofReal_inj]
      exact hreal
    simpa [levelHyperplane, hp23] using hlevel

/-- Intersecting both Plücker hyperplanes on this graph chart is equivalent to the master residual. -/
theorem lorentzTiltPlucker_two_hyperplanes_iff_quadric (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (tiltHyperplane R α (lorentzTiltPlucker R α L x) ∧
      levelHyperplane c0 (lorentzTiltPlucker R α L x)) ↔
        lorentzTiltQuadric R α c0 L x = 0 := by
  constructor
  · exact fun h => (lorentzTiltPlucker_level_iff_quadric R α c0 L x).mp h.2
  · intro h
    exact ⟨(lorentzTiltPlucker_tilt_hyperplane R α L x).1,
      (lorentzTiltPlucker_level_iff_quadric R α c0 L x).mpr h⟩

/-- Squared ellipsoid radius after completing the square in the tilted axis. -/
noncomputable def ellipsoidRadiusSq (R α c0 : ℝ) : ℝ :=
  R ^ 2 / (1 - α ^ 2) - c0

private lemma lorentzTiltQuadric_ellipsoid_complete_sq_alg (R α c0 u0 u1 u2 : ℝ)
    (hA : 1 - α ^ 2 ≠ 0) :
    (1 - α ^ 2) * u0 ^ 2 - 2 * α * R * u0 + u1 ^ 2 + u2 ^ 2 - (R ^ 2 - c0) =
      (1 - α ^ 2) * (u0 - α * R / (1 - α ^ 2)) ^ 2 +
        u1 ^ 2 + u2 ^ 2 - (R ^ 2 / (1 - α ^ 2) - c0) := by
  field_simp [hA]
  ring

lemma lorentzTiltQuadric_ellipsoid_complete_sq (R α c0 : ℝ)
    (hA : 1 - α ^ 2 ≠ 0) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    lorentzTiltQuadric R α c0 L x =
      (1 - α ^ 2) * ((L *ᵥ x) 0 - α * R / (1 - α ^ 2)) ^ 2 +
        ((L *ᵥ x) 1) ^ 2 + ((L *ᵥ x) 2) ^ 2 - ellipsoidRadiusSq R α c0 :=
  lorentzTiltQuadric_ellipsoid_complete_sq_alg R α c0
    ((L *ᵥ x) 0) ((L *ᵥ x) 1) ((L *ᵥ x) 2) hA

/-- Normalized `w = 1` representative in the subluminal ellipsoid chart. -/
noncomputable def ellipsoidChart (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : HomPoint4 ℝ :=
  let u := L *ᵥ x
  let ρ := Real.sqrt (ellipsoidRadiusSq R α c0)
  ⟨Real.sqrt (1 - α ^ 2) * (u 0 - α * R / (1 - α ^ 2)) / ρ,
    u 1 / ρ, u 2 / ρ, 1⟩

/-- On the subluminal chart, `ellipsoidHom` is the master residual divided by its positive radius square. -/
theorem ellipsoidHom_ellipsoidChart (R α c0 : ℝ)
    (hα : α ^ 2 < 1) (hρ : 0 < ellipsoidRadiusSq R α c0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ellipsoidHom (ellipsoidChart R α c0 L x) =
      lorentzTiltQuadric R α c0 L x / ellipsoidRadiusSq R α c0 := by
  have hA : 0 < 1 - α ^ 2 := sub_pos.mpr hα
  have hA0 : 0 ≤ 1 - α ^ 2 := le_of_lt hA
  have hAne : 1 - α ^ 2 ≠ 0 := ne_of_gt hA
  have hρ0 : 0 ≤ ellipsoidRadiusSq R α c0 := le_of_lt hρ
  have hρne : ellipsoidRadiusSq R α c0 ≠ 0 := ne_of_gt hρ
  simp only [ellipsoidHom, ellipsoidChart]
  rw [div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hA0,
    Real.sq_sqrt hρ0, lorentzTiltQuadric_ellipsoid_complete_sq R α c0 hAne L x]
  field_simp [hρne, hAne]

/-- The determinant section is the existing homogeneous ellipsoid zero set in this chart. -/
theorem lorentzTiltPlucker_level_iff_ellipsoidHom (R α c0 : ℝ)
    (hα : α ^ 2 < 1) (hρ : 0 < ellipsoidRadiusSq R α c0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    levelHyperplane c0 (lorentzTiltPlucker R α L x) ↔
      ellipsoidHom (ellipsoidChart R α c0 L x) = 0 := by
  rw [lorentzTiltPlucker_level_iff_quadric,
    ellipsoidHom_ellipsoidChart R α c0 hα hρ L x, div_eq_zero_iff]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right (ne_of_gt hρ)⟩

/-- At zero tilt, the repository's triaxial whitening matrix gives the usual normalized
semi-axis chart with homogeneous coordinate `w = 1`. -/
private theorem homPoint4_ext {P Q : HomPoint4 ℝ}
    (hx : P.x = Q.x) (hy : P.y = Q.y) (hz : P.z = Q.z) (hw : P.w = Q.w) :
    P = Q := by
  cases P
  cases Q
  dsimp only at hx hy hz hw
  rw [hx, hy, hz, hw]

theorem ellipsoidChart_triaxial (R : ℝ) (hR : 0 < R)
    (p : InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.TriaxialEllipsoidParams)
    (x : Fin 3 → ℝ) :
    ellipsoidChart R 0 0
        (InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.triaxialWhiteningMatrix p) x =
      ⟨x 0 / (p.a * R), x 1 / (p.b * R), x 2 / (p.c * R), 1⟩ := by
  have hsqrt : Real.sqrt (R ^ 2) = R := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hR]
  apply homPoint4_ext <;>
    simp [ellipsoidChart, ellipsoidRadiusSq, hsqrt,
      InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.triaxialWhiteningMatrix,
      Matrix.mulVec_diagonal] <;>
    field_simp [p.ha.ne', p.hb.ne', p.hc.ne', hR.ne']

/-- The zero-tilt determinant shell for the existing triaxial ellipsoid parameters is its
normalized homogeneous ellipsoid equation. -/
theorem lorentzTiltPlucker_triaxialNullShell_iff_ellipsoidHom (R : ℝ) (hR : 0 < R)
    (p : InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.TriaxialEllipsoidParams)
    (x : Fin 3 → ℝ) :
    levelHyperplane 0
        (lorentzTiltPlucker R 0
          (InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.triaxialWhiteningMatrix p) x) ↔
      ellipsoidHom ⟨x 0 / (p.a * R), x 1 / (p.b * R), x 2 / (p.c * R), 1⟩ = 0 := by
  have hα : (0 : ℝ) ^ 2 < 1 := by norm_num
  have hρ : 0 < ellipsoidRadiusSq R 0 0 := by
    rw [show ellipsoidRadiusSq R 0 0 = R ^ 2 by simp [ellipsoidRadiusSq]]
    exact sq_pos_of_pos hR
  rw [lorentzTiltPlucker_level_iff_ellipsoidHom R 0 0 hα hρ
    (InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering.triaxialWhiteningMatrix p) x,
    ellipsoidChart_triaxial R hR p x]

/-- Normalized `w = 1` representative in the null-tilt paraboloid chart. -/
def paraboloidChart (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : HomPoint4 ℝ :=
  let u := L *ᵥ x
  ⟨u 1, u 2, 2 * α * R * u 0 + (R ^ 2 - c0), 1⟩

private theorem paraboloidHom_paraboloidChart_alg (R α c0 u0 u1 u2 : ℝ)
    (hα : α ^ 2 = 1) :
    u1 ^ 2 + u2 ^ 2 - (2 * α * R * u0 + (R ^ 2 - c0)) * 1 =
      (1 - α ^ 2) * u0 ^ 2 - 2 * α * R * u0 + u1 ^ 2 + u2 ^ 2 - (R ^ 2 - c0) := by
  rw [hα]
  ring

/-- At `α² = 1`, the existing homogeneous paraboloid form equals the residual. -/
theorem paraboloidHom_paraboloidChart (R α c0 : ℝ)
    (hα : α ^ 2 = 1) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    paraboloidHom (paraboloidChart R α c0 L x) =
      lorentzTiltQuadric R α c0 L x := by
  simp only [paraboloidHom, paraboloidChart, lorentzTiltQuadric]
  exact paraboloidHom_paraboloidChart_alg R α c0
    ((L *ᵥ x) 0) ((L *ᵥ x) 1) ((L *ᵥ x) 2) hα

/-- At null tilt, the Plücker level is equivalent to the existing homogeneous paraboloid. -/
theorem lorentzTiltPlucker_level_iff_paraboloidHom (R α c0 : ℝ)
    (hα : α ^ 2 = 1) (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    levelHyperplane c0 (lorentzTiltPlucker R α L x) ↔
      paraboloidHom (paraboloidChart R α c0 L x) = 0 := by
  rw [lorentzTiltPlucker_level_iff_quadric,
    paraboloidHom_paraboloidChart R α c0 hα L x]

/-- Neck discriminant separating the connected, critical, and separated regimes. -/
noncomputable def scissionNeckDelta (R α c0 : ℝ) : ℝ :=
  -(R ^ 2 / (α ^ 2 - 1) + c0)

private lemma lorentzTiltQuadric_superluminal_complete_sq_alg (R α c0 u0 u1 u2 : ℝ)
    (hA : α ^ 2 - 1 ≠ 0) :
    (1 - α ^ 2) * u0 ^ 2 - 2 * α * R * u0 + u1 ^ 2 + u2 ^ 2 - (R ^ 2 - c0) =
      u1 ^ 2 + u2 ^ 2 -
        (α ^ 2 - 1) * (u0 + α * R / (α ^ 2 - 1)) ^ 2 -
        (-(R ^ 2 / (α ^ 2 - 1) + c0)) := by
  field_simp [hA]
  ring

/-- Complete square in the superluminal axis. -/
lemma lorentzTiltQuadric_superluminal_complete_sq (R α c0 : ℝ)
    (hA : α ^ 2 - 1 ≠ 0) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    lorentzTiltQuadric R α c0 L x =
      (L *ᵥ x) 1 ^ 2 + (L *ᵥ x) 2 ^ 2 -
        (α ^ 2 - 1) * ((L *ᵥ x) 0 + α * R / (α ^ 2 - 1)) ^ 2 -
        scissionNeckDelta R α c0 :=
  lorentzTiltQuadric_superluminal_complete_sq_alg R α c0
    ((L *ᵥ x) 0) ((L *ᵥ x) 1) ((L *ᵥ x) 2) hA

/-- Normalized `w = 1` representative in the one-sheet hyperboloid chart. -/
noncomputable def hyperboloidChart (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : HomPoint4 ℝ :=
  let u := L *ᵥ x
  let ρ := Real.sqrt (scissionNeckDelta R α c0)
  ⟨u 1 / ρ, u 2 / ρ,
    Real.sqrt (α ^ 2 - 1) * (u 0 + α * R / (α ^ 2 - 1)) / ρ, 1⟩

/-- The existing one-sheet hyperboloid form is the residual divided by positive `Δ`. -/
theorem hyperboloidHom_hyperboloidChart (R α c0 : ℝ)
    (hα : 1 < α ^ 2) (hΔ : 0 < scissionNeckDelta R α c0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    hyperboloidHom (hyperboloidChart R α c0 L x) =
      lorentzTiltQuadric R α c0 L x / scissionNeckDelta R α c0 := by
  have hA : 0 < α ^ 2 - 1 := sub_pos.mpr hα
  have hA0 : 0 ≤ α ^ 2 - 1 := le_of_lt hA
  have hAne : α ^ 2 - 1 ≠ 0 := ne_of_gt hA
  have hΔ0 : 0 ≤ scissionNeckDelta R α c0 := le_of_lt hΔ
  have hΔne : scissionNeckDelta R α c0 ≠ 0 := ne_of_gt hΔ
  have hcomplete := lorentzTiltQuadric_superluminal_complete_sq R α c0 hAne L x
  simp only [hyperboloidHom, hyperboloidChart]
  rw [div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hA0,
    Real.sq_sqrt hΔ0, hcomplete]
  field_simp [hΔne, hAne]

/-- The one-sheet Plücker level is equivalent to the existing homogeneous hyperboloid. -/
theorem lorentzTiltPlucker_level_iff_hyperboloidHom (R α c0 : ℝ)
    (hα : 1 < α ^ 2) (hΔ : 0 < scissionNeckDelta R α c0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    levelHyperplane c0 (lorentzTiltPlucker R α L x) ↔
      hyperboloidHom (hyperboloidChart R α c0 L x) = 0 := by
  rw [lorentzTiltPlucker_level_iff_quadric,
    hyperboloidHom_hyperboloidChart R α c0 hα hΔ L x, div_eq_zero_iff]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right (ne_of_gt hΔ)⟩

/-- Degenerate homogeneous cone form on `HomPoint4`, independent of the chart coordinate `w`. -/
def scissionConeForm (P : HomPoint4 ℝ) : ℝ := P.x ^ 2 + P.y ^ 2 - P.z ^ 2

/-- Normalized point in the critical scission cone chart (`Δ = 0`). -/
def scissionConeChart (R α : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : HomPoint4 ℝ :=
  let u := L *ᵥ x
  ⟨u 1, u 2, Real.sqrt (α ^ 2 - 1) * (u 0 + α * R / (α ^ 2 - 1)), 1⟩

/-- At the critical value `Δ = 0`, the cone form is exactly the real residual. -/
theorem scissionConeForm_scissionConeChart (R α c0 : ℝ)
    (hα : 1 < α ^ 2) (hΔ : scissionNeckDelta R α c0 = 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    scissionConeForm (scissionConeChart R α L x) =
      lorentzTiltQuadric R α c0 L x := by
  have hA : 0 ≤ α ^ 2 - 1 := le_of_lt (sub_pos.mpr hα)
  have hAne : α ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hα)
  rw [lorentzTiltQuadric_superluminal_complete_sq R α c0 hAne L x, hΔ]
  simp only [scissionConeForm, scissionConeChart]
  rw [mul_pow, Real.sq_sqrt hA]
  simp

/-- The critical Plücker level is equivalent to the local homogeneous cone equation. -/
theorem lorentzTiltPlucker_level_iff_scissionConeForm (R α c0 : ℝ)
    (hα : 1 < α ^ 2) (hΔ : scissionNeckDelta R α c0 = 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    levelHyperplane c0 (lorentzTiltPlucker R α L x) ↔
      scissionConeForm (scissionConeChart R α L x) = 0 := by
  rw [lorentzTiltPlucker_level_iff_quadric,
    ← scissionConeForm_scissionConeChart R α c0 hα hΔ L x]

/-- Swap homogeneous `z` and `w` to express the two-sheet sign pattern using the existing ellipsoid form. -/
def swapHomPoint4ZW (P : HomPoint4 ℝ) : HomPoint4 ℝ := ⟨P.x, P.y, P.w, P.z⟩

/-- Normalized point in the separated two-sheet chart (`Δ < 0`). -/
noncomputable def twoSheetEllipsoidChart (R α c0 : ℝ)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : HomPoint4 ℝ :=
  let u := L *ᵥ x
  let μ := Real.sqrt (-scissionNeckDelta R α c0)
  ⟨u 1 / μ, u 2 / μ,
    Real.sqrt (α ^ 2 - 1) * (u 0 + α * R / (α ^ 2 - 1)) / μ, 1⟩

private lemma normalized_ellipsoid_expression (x y z d : ℝ) (hd : 0 < d) :
    (x / Real.sqrt d) ^ 2 + (y / Real.sqrt d) ^ 2 + 1 -
        (z / Real.sqrt d) ^ 2 = (x ^ 2 + y ^ 2 - z ^ 2 + d) / d := by
  have hd0 : 0 ≤ d := le_of_lt hd
  have hdne : d ≠ 0 := ne_of_gt hd
  rw [div_pow, div_pow, div_pow, Real.sq_sqrt hd0]
  field_simp [hdne]
  ring

/-- After the `z/w` swap, the existing ellipsoid homogeneous form is the normalized residual. -/
theorem ellipsoidHom_swapZW_twoSheetChart (R α c0 : ℝ)
    (hα : 1 < α ^ 2) (hΔ : scissionNeckDelta R α c0 < 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    ellipsoidHom (swapHomPoint4ZW (twoSheetEllipsoidChart R α c0 L x)) =
      lorentzTiltQuadric R α c0 L x / (-scissionNeckDelta R α c0) := by
  let u := L *ᵥ x
  let A := α ^ 2 - 1
  let d := -scissionNeckDelta R α c0
  let z := Real.sqrt A * (u 0 + α * R / A)
  have hA0 : 0 ≤ A := le_of_lt (sub_pos.mpr hα)
  have hAne : α ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hα)
  have hd : 0 < d := neg_pos.mpr hΔ
  have hcomplete := lorentzTiltQuadric_superluminal_complete_sq R α c0 hAne L x
  have hnum : u 1 ^ 2 + u 2 ^ 2 - z ^ 2 + d = lorentzTiltQuadric R α c0 L x := by
    dsimp [z, d, A, u]
    rw [mul_pow, Real.sq_sqrt (le_of_lt (sub_pos.mpr hα))]
    rw [hcomplete]
    ring
  have hscale := normalized_ellipsoid_expression (u 1) (u 2) z d hd
  have hfinal :
      (u 1 / Real.sqrt d) ^ 2 + (u 2 / Real.sqrt d) ^ 2 + 1 -
          (z / Real.sqrt d) ^ 2 =
        lorentzTiltQuadric R α c0 L x / d := by
    calc (u 1 / Real.sqrt d) ^ 2 + (u 2 / Real.sqrt d) ^ 2 + 1 -
            (z / Real.sqrt d) ^ 2
        = (u 1 ^ 2 + u 2 ^ 2 - z ^ 2 + d) / d := hscale
      _ = lorentzTiltQuadric R α c0 L x / d := by rw [hnum]
  simp only [ellipsoidHom, swapHomPoint4ZW, twoSheetEllipsoidChart]
  simpa [u, A, d, z] using hfinal

/-- The separated two-sheet Plücker level is the zero set of the swapped ellipsoid form. -/
theorem lorentzTiltPlucker_level_iff_twoSheetEllipsoidHom (R α c0 : ℝ)
    (hα : 1 < α ^ 2) (hΔ : scissionNeckDelta R α c0 < 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    levelHyperplane c0 (lorentzTiltPlucker R α L x) ↔
      ellipsoidHom (swapHomPoint4ZW (twoSheetEllipsoidChart R α c0 L x)) = 0 := by
  rw [lorentzTiltPlucker_level_iff_quadric,
    ellipsoidHom_swapZW_twoSheetChart R α c0 hα hΔ L x, div_eq_zero_iff]
  exact ⟨fun h => Or.inl h,
    fun h => h.resolve_right (ne_of_gt (neg_pos.mpr hΔ))⟩

/-- At `α = 1`, the `(u₀)²` term cancels identically at `p23 = 1`, giving an exact
elliptic paraboloid with no singular `p23 → 0` limit. -/
theorem det_lorentzTiltHermitian_paraboloid (R : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    (lorentzTiltHermitian R 1 L x).det =
      ((R ^ 2 + 2 * R * (L *ᵥ x) 0 - (L *ᵥ x) 1 ^ 2 - (L *ᵥ x) 2 ^ 2 : ℝ) : ℂ) := by
  simpa using det_lorentzTiltHermitian R 1 L x

/-- Completing the square for `α² ≠ 1` puts the `p01 = c0` section in canonical
single-axis scission form along `u₀` centered at `u_* = -α R / (α² - 1)`. -/
theorem lorentzTiltHermitian_scission_canonical (R α c0 : ℝ) (hα : α ^ 2 - 1 ≠ 0)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    let u := L *ᵥ x
    let uStar := -(α * R) / (α ^ 2 - 1)
    let delta := -(R ^ 2 / (α ^ 2 - 1) + c0)
    (lorentzTiltPlucker R α L x).p01 = (c0 : ℂ) ↔
      u 1 ^ 2 + u 2 ^ 2 - (α ^ 2 - 1) * (u 0 - uStar) ^ 2 = delta := by
  intro u uStar delta
  have hp23 := (lorentzTiltPlucker_tilt_hyperplane R α L x).2
  have hlevel :
      (lorentzTiltPlucker R α L x).p01 = (c0 : ℂ) ↔
        levelHyperplane c0 (lorentzTiltPlucker R α L x) := by
    simp [levelHyperplane, hp23]
  have hcenter : u 0 + α * R / (α ^ 2 - 1) = u 0 - uStar := by
    dsimp [uStar]
    ring
  rw [hlevel, lorentzTiltPlucker_level_iff_quadric,
    lorentzTiltQuadric_superluminal_complete_sq R α c0 hα L x, ← hcenter]
  rw [sub_eq_zero]
  simp [u, delta, scissionNeckDelta]

/-- Exact `2 × 2` Cayley–Hamilton identity on the Lorentz-tilted slice:
`X² - (2 x⁰) • X + (det X) • 1 = 0`. -/
theorem lorentzTilt_cayley_hamilton (R α : ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) :
    let X := lorentzTiltHermitian R α L x
    let x0 := R + α * (L *ᵥ x) 0
    X * X - ((2 * x0 : ℝ) : ℂ) • X + X.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  intro X x0
  rw [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, x0, lorentzTiltHermitian] <;> ring

/-- On the Hermitian slice, a matrix with `Tr(X) = 0` and `det(X) = 0` vanishes identically
(the unique Hermitian cone vertex, contrasting with nonzero nilpotent generators on `M₂(ℝ)`). -/
theorem hermitian_trace_det_zero_iff_zero (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.IsHermitian) :
    (X.trace = 0 ∧ X.det = 0) ↔ X = 0 := by
  constructor
  · rintro ⟨htr, hdet⟩
    have h11 : X 1 1 = -X 0 0 := by
      rw [Matrix.trace_fin_two] at htr
      linear_combination htr
    have h10 : X 1 0 = star (X 0 1) := by
      have h := congrFun (congrFun hX.eq 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    have h00_re : star (X 0 0) = X 0 0 := by
      have h := congrFun (congrFun hX.eq 0) 0
      simpa [Matrix.conjTranspose_apply] using h
    have h00_im : (X 0 0).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [RCLike.star_def] using h00_re)
    rw [Matrix.det_fin_two, h11, h10] at hdet
    have hsum : (X 0 0).re ^ 2 + Complex.normSq (X 0 1) = 0 := by
      have hns : X 0 1 * star (X 0 1) = (Complex.normSq (X 0 1) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj]
      have h00c : X 0 0 = ((X 0 0).re : ℂ) := Complex.ext rfl h00_im
      rw [hns, h00c] at hdet
      have hre := congrArg Complex.re hdet
      push_cast at hre
      simp [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im] at hre
      nlinarith
    have hre0 : (X 0 0).re = 0 := by nlinarith [Complex.normSq_nonneg (X 0 1)]
    have h01_ns : Complex.normSq (X 0 1) = 0 := by nlinarith [sq_nonneg (X 0 0).re]
    have h00 : X 0 0 = 0 := Complex.ext hre0 h00_im
    have h01 : X 0 1 = 0 := Complex.normSq_eq_zero.mp h01_ns
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · change X 1 0 = 0; rw [h10, h01, star_zero]
    · change X 1 1 = 0; rw [h11, h00, neg_zero]
  · rintro rfl
    simp

/-! ## 2. Sylvester-Inertia `AxisSign` Signed Soldering on `Q₄(ℂ)` -/

/-- Sylvester inertia sign for a diagonalized quadratic form `Lᵀ Σ L`. -/
inductive AxisSign
  | pos
  | zero
  | neg
  deriving DecidableEq, Repr

instance : Inhabited AxisSign := ⟨AxisSign.pos⟩

def AxisSign.toReal : AxisSign → ℝ
  | .pos => 1
  | .zero => 0
  | .neg => -1

def AxisSign.phase : AxisSign → ℂ
  | .pos => 1
  | .zero => 0
  | .neg => Complex.I

theorem AxisSign.phase_sq (s : AxisSign) : s.phase ^ 2 = (s.toReal : ℂ) := by
  cases s <;> simp [AxisSign.phase, AxisSign.toReal, sq, Complex.I_mul_I]

/-- Signed Pauli soldering `X ∈ M₂(ℂ)` staying on `Q₄(ℂ)` via `graphPlucker` while
realizing any inertia signature `(ε₀, ε₁, ε₂) ∈ {+1, 0, -1}³` with real whitening `L`. -/
def signedQuadricSolder (R : ℝ) (ε : Fin 3 → AxisSign)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w : Fin 3 → ℂ := fun k => (ε k).phase * ((L *ᵥ x) k : ℂ)
  !![(R : ℂ) + w 2, w 0 - Complex.I * w 1;
     w 0 + Complex.I * w 1, (R : ℂ) - w 2]

/-- Finite-chart Plücker–Klein coordinates of `signedQuadricSolder`. -/
def signedQuadricPlucker (R : ℝ) (ε : Fin 3 → AxisSign)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Plucker6 ℂ :=
  graphPlucker (signedQuadricSolder R ε L x)

theorem signedQuadricPlucker_on_klein (R : ℝ) (ε : Fin 3 → AxisSign)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    kleinQ (signedQuadricPlucker R ε L x) = 0 :=
  kleinQ_graphPlucker _

theorem det_signedQuadricSolder (R : ℝ) (ε : Fin 3 → AxisSign)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (signedQuadricSolder R ε L x).det =
      ((R ^ 2 - ∑ k : Fin 3, (ε k).toReal * (L *ᵥ x) k ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [signedQuadricSolder, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.sum_univ_three]
  have h0 := AxisSign.phase_sq (ε 0)
  have h1 := AxisSign.phase_sq (ε 1)
  have h2 := AxisSign.phase_sq (ε 2)
  push_cast
  linear_combination
    -(((L *ᵥ x) 0 : ℂ) ^ 2) * h0
    + ((ε 1).phase ^ 2 * ((L *ᵥ x) 1 : ℂ) ^ 2) * Complex.I_sq
    - (((L *ᵥ x) 1 : ℂ) ^ 2) * h1
    - (((L *ᵥ x) 2 : ℂ) ^ 2) * h2

/-- Real inertia sign `sign(t) ∈ {pos, zero, neg}` of a real scalar. -/
def axisSignOfReal (t : ℝ) : AxisSign :=
  if 0 < t then AxisSign.pos else if t < 0 then AxisSign.neg else AxisSign.zero

/-- Non-negative real confocal amplitude whitening `diag(|a² - λ|⁻¹/², |b² - λ|⁻¹/², |c² - λ|⁻¹/²)`. -/
def confocalAbsWhitening (p : ConfocalTriaxialAxes) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![(Real.sqrt |p.a ^ 2 - lam|)⁻¹,
      (Real.sqrt |p.b ^ 2 - lam|)⁻¹,
      (Real.sqrt |p.c ^ 2 - lam|)⁻¹]

/-- Inertia signs `(sign(a² - λ), sign(b² - λ), sign(c² - λ))` of a confocal quadric. -/
def confocalAxisSign (p : ConfocalTriaxialAxes) (lam : ℝ) : Fin 3 → AxisSign :=
  ![axisSignOfReal (p.a ^ 2 - lam),
    axisSignOfReal (p.b ^ 2 - lam),
    axisSignOfReal (p.c ^ 2 - lam)]

private theorem axisSignOfReal_div_abs {t : ℝ} (ht : t ≠ 0) :
    (axisSignOfReal t).toReal / |t| = t⁻¹ := by
  unfold axisSignOfReal
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hnot : ¬ (0 < t) := not_lt.mpr hneg.le
    simp only [hnot, hneg, ↓reduceIte, AxisSign.toReal, abs_of_neg hneg]
    field_simp [hneg.ne]
  · simp only [hpos, ↓reduceIte, AxisSign.toReal, abs_of_pos hpos]
    field_simp [hpos.ne']

theorem confocal_signedQuadricSolder_det (p : ConfocalTriaxialAxes) (lam : ℝ)
    (ha : p.a ^ 2 - lam ≠ 0) (hb : p.b ^ 2 - lam ≠ 0) (hc : p.c ^ 2 - lam ≠ 0)
    (x : Fin 3 → ℝ) :
    (signedQuadricSolder 1 (confocalAxisSign p lam) (confocalAbsWhitening p lam) x).det =
      ((1 - confocalQuadForm p lam x : ℝ) : ℂ) := by
  rw [det_signedQuadricSolder]
  congr 1
  have h2w :
      (![(Real.sqrt |p.a ^ 2 - lam|)⁻¹,
          (Real.sqrt |p.b ^ 2 - lam|)⁻¹,
          (Real.sqrt |p.c ^ 2 - lam|)⁻¹] : Fin 3 → ℝ) 2 =
        (Real.sqrt |p.c ^ 2 - lam|)⁻¹ := rfl
  simp only [Fin.sum_univ_three, confocalAxisSign, confocalAbsWhitening,
    Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, h2w]
  have h2s' :
      (![axisSignOfReal (p.a ^ 2 - lam),
          axisSignOfReal (p.b ^ 2 - lam),
          axisSignOfReal (p.c ^ 2 - lam)] : Fin 3 → AxisSign) 2 =
        axisSignOfReal (p.c ^ 2 - lam) := rfl
  rw [h2s']
  have hterm : ∀ (t r : ℝ), t ≠ 0 →
      (axisSignOfReal t).toReal * ((Real.sqrt |t|)⁻¹ * r) ^ 2 = r ^ 2 / t := by
    intro t r ht
    rw [mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg t)]
    calc (axisSignOfReal t).toReal * ((|t|)⁻¹ * r ^ 2)
        = ((axisSignOfReal t).toReal / |t|) * r ^ 2 := by ring
      _ = t⁻¹ * r ^ 2 := by rw [axisSignOfReal_div_abs ht]
      _ = r ^ 2 / t := by ring
  rw [hterm (p.a ^ 2 - lam) (x 0) ha,
    hterm (p.b ^ 2 - lam) (x 1) hb,
    hterm (p.c ^ 2 - lam) (x 2) hc]
  unfold confocalQuadForm
  ring

/-! ## 3. Euclidean Real Slice, Projective Chart Inversion & Nix–Swiatecki Slope/Diff -/

/-- Euclidean / quaternionic `2 × 2` matrix slice `det = x₀² + x₁² + x₂² + x₃²`. -/
def euclidQuatMat (x0 x1 x2 x3 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x0 : ℂ) + Complex.I * (x3 : ℂ), (x2 : ℂ) + Complex.I * (x1 : ℂ);
     -(x2 : ℂ) + Complex.I * (x1 : ℂ), (x0 : ℂ) - Complex.I * (x3 : ℂ)]

theorem euclidQuatMat_mul_conj (x0 x1 x2 x3 : ℝ) :
    (euclidQuatMat x0 x1 x2 x3)ᴴ * euclidQuatMat x0 x1 x2 x3 =
      ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [euclidQuatMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · linear_combination -((x3 : ℂ) ^ 2 + (x1 : ℂ) ^ 2) * Complex.I_sq
  · ring
  · ring
  · linear_combination -((x1 : ℂ) ^ 2 + (x3 : ℂ) ^ 2) * Complex.I_sq

theorem real_slices_det_signatures (R x0 x1 x2 x3 : ℝ) :
    (InfoGeometry.Quantum.PauliSoldering.solder
        ((R : ℂ), (x1 : ℂ), (x2 : ℂ), (x3 : ℂ))).det =
      ((R ^ 2 - (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) : ℝ) : ℂ) ∧
      (hyperboloidMat x1 x2 x3 x0).det = ((x1 ^ 2 + x2 ^ 2 - x3 ^ 2 - x0 ^ 2 : ℝ) : ℂ) ∧
      (euclidQuatMat x0 x1 x2 x3).det = ((x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [InfoGeometry.Quantum.PauliSoldering.casimir_as_determinant]
    push_cast
    ring
  · rw [Matrix.det_fin_two]
    simp only [hyperboloidMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  · rw [Matrix.det_fin_two]
    simp only [euclidQuatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    linear_combination -((x1 : ℂ) ^ 2 + (x3 : ℂ) ^ 2) * Complex.I_sq

theorem real_slices_all_on_klein (R x0 x1 x2 x3 : ℝ) :
    kleinQ (graphPlucker (InfoGeometry.Quantum.PauliSoldering.solder
      ((R : ℂ), (x1 : ℂ), (x2 : ℂ), (x3 : ℂ)))) = 0 ∧
      kleinQ (graphPlucker (hyperboloidMat x1 x2 x3 x0)) = 0 ∧
      kleinQ (graphPlucker (euclidQuatMat x0 x1 x2 x3)) = 0 :=
  ⟨kleinQ_graphPlucker _, kleinQ_graphPlucker _, kleinQ_graphPlucker _⟩

/-- Upper affine chart (`p01 = 1`) of `Q₄(ℂ)`, dual to `graphPlucker` (`p23 = 1`)
under matrix inversion `X ↦ X⁻¹`. -/
def upperChartPlucker (X : Matrix (Fin 2) (Fin 2) ℂ) : Plucker6 ℂ :=
  ⟨1, X 0 1, X 1 1, -X 0 0, -X 1 0, X.det⟩

private theorem upperChart_klein_scalar (a b c d : ℂ) :
    1 * (a * d - b * c) - b * -c + d * -a = 0 := by
  ring

theorem upperChartPlucker_on_klein (X : Matrix (Fin 2) (Fin 2) ℂ) :
    kleinQ (upperChartPlucker X) = 0 := by
  unfold kleinQ upperChartPlucker
  rw [Matrix.det_fin_two]
  exact upperChart_klein_scalar (X 0 0) (X 0 1) (X 1 0) (X 1 1)

/-- Componentwise scalar multiplication of a `Plucker6 ℂ` vector. -/
def pluckerScale (c : ℂ) (p : Plucker6 ℂ) : Plucker6 ℂ :=
  ⟨c * p.p01, c * p.p02, c * p.p03, c * p.p12, c * p.p13, c * p.p23⟩

theorem graphPlucker_eq_smul_upperChartPlucker_inv (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : X.det ≠ 0) :
    graphPlucker X = pluckerScale X.det (upperChartPlucker X⁻¹) := by
  have hinv_det : X⁻¹.det = X.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hinv_entries : X⁻¹ = X.det⁻¹ • !![X 1 1, -X 0 1; -X 1 0, X 0 0] := by
    ext i j
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [Ring.inverse_eq_inv', smul_eq_mul]
  have hmul : X.det * X.det⁻¹ = 1 := mul_inv_cancel₀ hX
  rw [graphPlucker_coordinates]
  unfold upperChartPlucker pluckerScale
  apply Plucker6.ext
  · change X.det = X.det * 1
    ring
  · change -X 0 1 = X.det * (X⁻¹ 0 1)
    rw [hinv_entries]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    rw [← mul_assoc, hmul, one_mul]
  · change X 0 0 = X.det * (X⁻¹ 1 1)
    rw [hinv_entries]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    rw [← mul_assoc, hmul, one_mul]
  · change -X 1 1 = X.det * (-(X⁻¹ 0 0))
    rw [hinv_entries]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul]
    rw [mul_neg, ← mul_assoc, hmul, one_mul]
  · change X 1 0 = X.det * (-(X⁻¹ 1 0))
    rw [hinv_entries]
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    rw [mul_neg, ← mul_assoc, hmul, one_mul, neg_neg]
  · change (1 : ℂ) = X.det * X⁻¹.det
    rw [hinv_det, hmul]

/-- Squared radius profile of the Nix–Swiatecki spheroidal end-cap as a function of `z`. -/
def capRadiusSq (s : NixSwiateckiSeamParams) (z : ℝ) : ℝ :=
  s.a1 ^ 2 * (1 - (z - s.z0) ^ 2 / s.c1 ^ 2)

/-- Squared radius profile of the Nix–Swiatecki hyperboloid neck as a function of `z`. -/
def neckRadiusSq (s : NixSwiateckiSeamParams) (z : ℝ) : ℝ :=
  s.a2 ^ 2 * (1 + z ^ 2 / s.c2 ^ 2)

theorem capRadiusSq_hasDerivAt (s : NixSwiateckiSeamParams) (z : ℝ) :
    HasDerivAt (capRadiusSq s) (2 * (s.a1 ^ 2 * (s.z0 - z) / s.c1 ^ 2)) z := by
  have hsub : HasDerivAt (fun t : ℝ => t - s.z0) 1 z := (hasDerivAt_id z).sub_const s.z0
  have hpow : HasDerivAt (fun t : ℝ => (t - s.z0) ^ 2) (2 * (z - s.z0) ^ 1 * 1) z :=
    hsub.pow 2
  have htot := ((hpow.div_const (s.c1 ^ 2)).const_sub 1).const_mul (s.a1 ^ 2)
  exact htot.congr_deriv (by ring)

theorem neckRadiusSq_hasDerivAt (s : NixSwiateckiSeamParams) (z : ℝ) :
    HasDerivAt (neckRadiusSq s) (2 * (s.a2 ^ 2 * z / s.c2 ^ 2)) z := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have htot := ((hpow.div_const (s.c2 ^ 2)).const_add 1).const_mul (s.a2 ^ 2)
  exact htot.congr_deriv (by ring)

/-- Exact `C¹` derivative matching of the end-cap and neck squared-radius profiles at `z = zs`. -/
theorem nixSwiatecki_radiusSq_c1_match (s : NixSwiateckiSeamParams) :
    let m := s.a2 ^ 2 * s.zs / s.c2 ^ 2
    capRadiusSq s s.zs = neckRadiusSq s s.zs ∧
      HasDerivAt (capRadiusSq s) (2 * m) s.zs ∧
      HasDerivAt (neckRadiusSq s) (2 * m) s.zs := by
  intro m
  refine ⟨s.hC0, ?_, neckRadiusSq_hasDerivAt s s.zs⟩
  exact (capRadiusSq_hasDerivAt s s.zs).congr_deriv (by dsimp [m]; rw [s.hC1])

/-- Exact Nix–Swiatecki difference equation `a₁² - a₂² = m z₀` relating the cap and neck
semi-axes to the shared seam slope `m = a₂² z_s / c₂²`. -/
theorem nixSwiatecki_difference_equation (s : NixSwiateckiSeamParams) :
    let m := s.a2 ^ 2 * s.zs / s.c2 ^ 2
    s.a1 ^ 2 - s.a2 ^ 2 = m * s.z0 := by
  intro m
  have hcap : s.a1 ^ 2 * ((s.zs - s.z0) ^ 2 / s.c1 ^ 2) = m * (s.z0 - s.zs) := by
    dsimp [m]
    calc s.a1 ^ 2 * ((s.zs - s.z0) ^ 2 / s.c1 ^ 2)
        = (s.a1 ^ 2 * (s.z0 - s.zs) / s.c1 ^ 2) * (s.z0 - s.zs) := by ring
      _ = (s.a2 ^ 2 * s.zs / s.c2 ^ 2) * (s.z0 - s.zs) := by rw [s.hC1]
  have hneck : s.a2 ^ 2 * (s.zs ^ 2 / s.c2 ^ 2) = m * s.zs := by
    dsimp [m]; ring
  have hC0' : s.a1 ^ 2 - s.a1 ^ 2 * ((s.zs - s.z0) ^ 2 / s.c1 ^ 2) =
      s.a2 ^ 2 + s.a2 ^ 2 * (s.zs ^ 2 / s.c2 ^ 2) := by
    linarith [s.hC0]
  rw [hcap, hneck] at hC0'
  linarith

/-! ## 4. Trap T16 Matrix Non-Commutativity Witnesses -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem lorentz_mat2c_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2c_noncomm_witness

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem lorentz_mat3r_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3r_noncomm_witness

end InfoGeometry.Nuclear.LorentzTiltSignedPluckerPencil
