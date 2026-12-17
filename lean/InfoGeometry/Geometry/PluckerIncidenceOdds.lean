/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Projective.KleinQuadric
import InfoGeometry.Geometry.IncidenceProjectiveCoordinate
import InfoGeometry.Geometry.IncidenceCycleAitchison
import InfoGeometry.Canonical.ArnoldCrossRatioDescent

/-!
# A Plücker chart for the two incidence cycles

Place the four minors of the two complementary products on four edges of a
zero-diagonal matrix. The Klein equation expresses its determinant as the
third complementary product. In an affine chart this turns the normalized
cycle weight into the cross ratio, including its derivative along curves.
-/

noncomputable section

namespace InfoGeometry.Geometry.PluckerIncidenceOdds

open InfoGeometry.Projective
open InfoGeometry.Projective.KleinQuadric
open InfoGeometry.Geometry.IncidenceTripleRatio
open InfoGeometry.Geometry.IncidenceProjectiveCoordinate
open InfoGeometry.Canonical.ArnoldCrossRatioDescent

variable {K : Type*} [Field K]

def table (P : Plucker6 K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, P.p01, P.p03; P.p12, 0, P.p23; 1, 1, 0]

theorem diagonal_zero (P : Plucker6 K) (i : Fin 3) : table P i i = 0 := by
  fin_cases i <;> rfl

theorem ordered_products (P : Plucker6 K) :
    forward (table P) = P.p01 * P.p23 ∧ reverse (table P) = P.p03 * P.p12 := by
  simp [table, forward, reverse]

theorem sum_eq_middle_iff (P : Plucker6 K) :
    forward (table P) + reverse (table P) = P.p02 * P.p13 ↔ P.IsKlein := by
  rw [(ordered_products P).1, (ordered_products P).2, Plucker6.IsKlein, Plucker6.kleinQ,
    ← sub_eq_zero (a := P.p01 * P.p23 + P.p03 * P.p12)]
  ring_nf

theorem table_det_iff (P : Plucker6 K) :
    (table P).det = P.p02 * P.p13 ↔ P.IsKlein := by
  rw [det_eq_cycles _ (diagonal_zero P), sum_eq_middle_iff]

theorem chart_defined (P : Plucker6 K) (h : P.IsKlein) (hn : P.p02 * P.p13 ≠ 0) :
    cyclePair (table P) ≠ 0 := by
  intro hz
  apply hn
  rw [← (sum_eq_middle_iff P).mpr h, show forward (table P) = 0 from congrArg Prod.fst hz,
    show reverse (table P) = 0 from congrArg Prod.snd hz, add_zero]

theorem chart_of_klein (P : Plucker6 K) (h : P.IsKlein) (hn : P.p02 * P.p13 ≠ 0) :
    sumChart (coordinate (table P) (chart_defined P h hn)) =
      affine (P.p01 * P.p23 / (P.p02 * P.p13)) := by
  have he := (sum_eq_middle_iff P).mpr h
  rw [sumChart_coordinate_eq_affine _ _ (he.trans_ne hn), he, (ordered_products P).1]

def minors (z : Fin 4 → K) : Plucker6 K :=
  Vec4.wedge ⟨z 0, z 1, z 2, z 3⟩ ⟨1, 1, 1, 1⟩

theorem minors_klein (z : Fin 4 → K) : (minors z).IsKlein :=
  Vec4.wedge_isKlein _ _

theorem chart_denominator (z : Fin 4 → K) (hz : Function.Injective z) :
    (minors z).p02 * (minors z).p13 ≠ 0 := by
  simp only [minors, Vec4.wedge, mul_one]
  exact mul_ne_zero (sub_ne_zero.mpr (hz.ne (by decide))) (sub_ne_zero.mpr (hz.ne (by decide)))

theorem projective_crossRatio (z : Fin 4 → K) (hz : Function.Injective z) :
    sumChart (coordinate (table (minors z))
      (chart_defined _ (minors_klein z) (chart_denominator z hz))) =
      affine (crossRatio (z 0) (z 1) (z 2) (z 3)) := by
  rw [chart_of_klein _ (minors_klein z) (chart_denominator z hz)]
  simp only [minors, Vec4.wedge, mul_one, crossRatio]

/-- The real scalar identity uses totalized division. Positivity is required
to interpret it as a probability, and separation for the projective chart. -/
theorem cycleWeight_crossRatio (z : Fin 4 → ℝ) :
    IncidenceCycleAitchison.probability (table (minors z)) =
      crossRatio (z 0) (z 1) (z 2) (z 3) := by
  rw [IncidenceCycleAitchison.probability, (sum_eq_middle_iff _).mpr (minors_klein z),
    (ordered_products _).1]
  simp only [minors, Vec4.wedge, mul_one, crossRatio]

theorem hasDerivAt_cycleWeight (f : Fin 4 → ℝ → ℝ) (v : Fin 4 → ℝ) (t : ℝ)
    (hf : ∀ i, HasDerivAt (f i) (v i) t) (hz : Function.Injective (fun i => f i t)) :
    HasDerivAt (fun s => IncidenceCycleAitchison.probability
      (table (minors (fun i => f i s))))
      (IncidenceCycleAitchison.probability (table (minors (fun i => f i t))) *
        crossRatioDlog ⟨fun i => f i t, hz⟩ v) t := by
  simp only [cycleWeight_crossRatio]
  exact hasDerivAt_crossRatio_four_curves f v t hf hz

/-- The order of the four real marks can make the probability interpretation fail. -/
theorem outside_simplex :
    IncidenceCycleAitchison.probability (table (minors ![0, 2, 1, 3])) = 4 := by
  rw [cycleWeight_crossRatio]
  norm_num [crossRatio]

end InfoGeometry.Geometry.PluckerIncidenceOdds
