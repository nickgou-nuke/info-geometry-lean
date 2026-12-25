/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoGeometry.Algebra.HodgeStarSignatureFour
import InfoGeometry.Projective.KleinQuadric
import InfoGeometry.Topology.PlabicCluster

/-!
# Euclidean Hodge and Klein coordinates in a signed Ptolemy chart

The pair order is (01,02,03,12,13,23), as in
`HodgeStarSignatureFour`. This is a coordinate bridge. It does not construct
a global super-Grassmannian bundle or identify a network's holonomy.
-/
namespace InfoGeometry.Canonical.ChiralKleinPlabicCoordinateBridge

open InfoGeometry.Projective.KleinQuadric
open InfoGeometry.Algebra.HodgeStarSignatureFour
open scoped Matrix BigOperators

/-- Coordinates in the order used by the Euclidean Hodge matrix. -/
def coords (p : Plucker6 ℝ) : Fin 6 → ℝ :=
  ![p.p01, p.p02, p.p03, p.p12, p.p13, p.p23]

/-- Reflection of the first basis vector of the oriented four-space. -/
def reflectFirst (p : Plucker6 ℝ) : Plucker6 ℝ :=
  ⟨-p.p01, -p.p02, -p.p03, p.p12, p.p13, p.p23⟩

theorem reflectFirst_involutive : Function.Involutive reflectFirst := by
  intro p
  cases p
  simp [reflectFirst]

theorem kleinQ_reflectFirst (p : Plucker6 ℝ) :
    (reflectFirst p).kleinQ = -p.kleinQ := by
  simp [reflectFirst, Plucker6.kleinQ]
  ring

theorem isKlein_reflectFirst (p : Plucker6 ℝ) :
    (reflectFirst p).IsKlein ↔ p.IsKlein := by
  simp [Plucker6.IsKlein, kleinQ_reflectFirst]

/-- The Euclidean Hodge pairing is twice the Klein quadratic form. -/
theorem hodge_pairing_eq_twice_kleinQ (p : Plucker6 ℝ) :
    dotProduct (coords p) ((hodgeEuclidean : Matrix (Fin 6) (Fin 6) ℝ).mulVec (coords p)) =
      2 * p.kleinQ := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, coords, hodgeEuclidean,
    Plucker6.kleinQ]
  ring

/-- The same reflection on the six-coordinate carrier. -/
def reflectCoords (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![-v 0, -v 1, -v 2, v 3, v 4, v 5]

theorem coords_reflectFirst (p : Plucker6 ℝ) :
    coords (reflectFirst p) = reflectCoords (coords p) := by
  ext i
  fin_cases i <;> rfl

/-- An orientation reversal anticommutes with the Euclidean Hodge star. -/
theorem hodge_reflectFirst (p : Plucker6 ℝ) :
    (hodgeEuclidean : Matrix (Fin 6) (Fin 6) ℝ).mulVec (coords (reflectFirst p)) =
      -reflectCoords ((hodgeEuclidean : Matrix (Fin 6) (Fin 6) ℝ).mulVec (coords p)) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coords, reflectFirst,
      reflectCoords, hodgeEuclidean]

/-- Reflection exchanges the repository's self-dual and anti-self-dual projectors. -/
theorem selfDual_reflectFirst (p : Plucker6 ℝ) :
    (projSelfDual : Matrix (Fin 6) (Fin 6) ℝ).mulVec (coords (reflectFirst p)) =
      reflectCoords ((projAntiSelfDual : Matrix (Fin 6) (Fin 6) ℝ).mulVec (coords p)) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, coords, reflectFirst,
      reflectCoords, projSelfDual, projAntiSelfDual, hodgeEuclidean,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

/-- The Klein equation is the signed Ptolemy relation in this chart. -/
theorem ptolemy_of_isKlein (p : Plucker6 ℝ) (hp : p.IsKlein) :
    p.p01 * p.p23 = p.p02 * p.p13 + p.p03 * (-p.p12) := by
  unfold Plucker6.IsKlein Plucker6.kleinQ at hp
  linarith

/-- The repository's face-weight identity on this signed chart. The
nonzero denominator specifies the chart domain. -/
theorem face_weight_of_isKlein (p : Plucker6 ℝ) (hp : p.IsKlein)
    (hden : p.p03 * (-p.p12) ≠ 0) :
    1 + (p.p02 * p.p13) * (p.p03 * (-p.p12))⁻¹ =
      (p.p01 * p.p23) * (p.p03 * (-p.p12))⁻¹ :=
  InfoGeometry.PlabicCluster.ptolemy_face_weight_add_one
    p.p01 p.p23 p.p02 p.p03 p.p13 (-p.p12) (ptolemy_of_isKlein p hp) hden

end InfoGeometry.Canonical.ChiralKleinPlabicCoordinateBridge
