/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PositiveMeasure
import InfoGeometry.Analysis.BipolarApolloniusReflectionMetric
import InfoGeometry.Physics.AitchisonRapidityApollonian
import InfoGeometry.Physics.HilbertApollonianProjectiveBridge

/-!
# Apollonius distance compositions in the existing binary simplex

The positive weights `‖s‖, ‖1-s‖` are normalized by the existing positive-
measure owner. Their binary logit is the existing Apollonius logarithmic
radius, and their rapidity is half that radius. The real open segment gives
a section; the fibers are exactly the Apollonius ratio loci.

Self-perturbation in the existing Aitchison operation gives the squared-
distance normalization. It doubles the logit and makes rapidity equal to the
Apollonius radius. The CLR and named logit-metric pullbacks retain these
different factors. Neither map is an identification of the punctured plane
with the binary simplex: the angular information is discarded.
-/

noncomputable section

namespace InfoGeometry.Canonical.ApolloniusAitchisonBridge

open InfoGeometry.Apollonius
open InfoGeometry.Physics.AitchisonRapidityApollonian

private theorem binaryPoint_ext {P Q : BinarySimplexPoint}
    (h : P.p = Q.p) : P = Q := by
  cases P with
  | mk p hp0 hp1 =>
    cases Q with
    | mk q hq0 hq1 =>
      change p = q at h
      subst q
      rfl

private theorem binaryLogit_injective :
    Function.Injective (fun P : BinarySimplexPoint => P.logit) := by
  intro P Q h
  apply binaryPoint_ext
  exact InfoGeometry.Physics.HilbertApollonianProjectiveBridge.logit_injective
    P.hp0 P.hp1 Q.hp0 Q.hp1 h

private theorem binaryOdds_injective :
    Function.Injective (fun P : BinarySimplexPoint => P.odds) := by
  intro P Q h
  apply binaryLogit_injective
  exact congrArg Real.log h

/-- Adapt the existing normalized positive measure to the existing binary
simplex carrier, without defining another normalization operation. -/
def binaryOfPositiveMeasure (w : PositiveMeasure (Fin 2) ℝ) :
    BinarySimplexPoint where
  p := PositiveMeasure.normalize w 0
  hp0 := (PositiveMeasure.normalize w).pos 0
  hp1 := by
    have hsum : PositiveMeasure.normalize w 0 +
        PositiveMeasure.normalize w 1 = 1 := by
      simpa only [PositiveMeasure.Z, Fin.sum_univ_two] using
        PositiveMeasure.Z_normalize w
    have hpos := (PositiveMeasure.normalize w).pos (1 : Fin 2)
    linarith

@[simp] theorem binaryOfPositiveMeasure_p
    (w : PositiveMeasure (Fin 2) ℝ) :
    (binaryOfPositiveMeasure w).p = w 0 / (w 0 + w 1) := by
  simp only [binaryOfPositiveMeasure, PositiveMeasure.normalize_apply,
    PositiveMeasure.Z, Fin.sum_univ_two]

theorem one_sub_binaryOfPositiveMeasure_p
    (w : PositiveMeasure (Fin 2) ℝ) :
    1 - (binaryOfPositiveMeasure w).p = w 1 / (w 0 + w 1) := by
  rw [binaryOfPositiveMeasure_p]
  have hsum : w 0 + w 1 ≠ 0 := ne_of_gt (add_pos (w.pos 0) (w.pos 1))
  field_simp [hsum] <;> ring

theorem binaryOfPositiveMeasure_odds
    (w : PositiveMeasure (Fin 2) ℝ) :
    (binaryOfPositiveMeasure w).odds = w 0 / w 1 := by
  change (binaryOfPositiveMeasure w).p /
    (1 - (binaryOfPositiveMeasure w).p) = w 0 / w 1
  rw [one_sub_binaryOfPositiveMeasure_p, binaryOfPositiveMeasure_p]
  have hsum : w 0 + w 1 ≠ 0 := ne_of_gt (add_pos (w.pos 0) (w.pos 1))
  field_simp [hsum, ne_of_gt (w.pos 1)]

/-- The two genuine distances to the distinguished foci, as an existing
positive-measure object. -/
def distanceWeights (s : PuncturedPlane) : PositiveMeasure (Fin 2) ℝ where
  mass := ![‖s.val‖, ‖1 - s.val‖]
  pos i := by
    fin_cases i
    · simpa using (norm_pos_iff.mpr s.property.1)
    · simpa using (norm_pos_iff.mpr
        (sub_ne_zero.mpr s.property.2.symm : (1 : ℂ) - s.val ≠ 0))

/-- Binary composition obtained by normalizing the unsquared focal distances. -/
def distanceComposition (s : PuncturedPlane) : BinarySimplexPoint :=
  binaryOfPositiveMeasure (distanceWeights s)

@[simp] theorem distanceComposition_p (s : PuncturedPlane) :
    (distanceComposition s).p = ‖s.val‖ / (‖s.val‖ + ‖1 - s.val‖) := by
  simpa [distanceComposition, distanceWeights] using
    binaryOfPositiveMeasure_p (distanceWeights s)

theorem distanceComposition_odds (s : PuncturedPlane) :
    (distanceComposition s).odds = ‖s.val‖ / ‖1 - s.val‖ := by
  simpa [distanceComposition, distanceWeights] using
    binaryOfPositiveMeasure_odds (distanceWeights s)

theorem distanceComposition_logit (s : PuncturedPlane) :
    (distanceComposition s).logit = eta s := by
  simp only [BinarySimplexPoint.logit, distanceComposition_odds,
    InfoGeometry.Apollonius.eta, crossRatio,
    InfoGeometry.Canonical.CayleyCriticalLineCircleBridge.cayleyToFugacity,
    norm_div]

theorem distanceComposition_rapidity (s : PuncturedPlane) :
    (distanceComposition s).rapidity = eta s / 2 := by
  rw [BinarySimplexPoint.rapidity, distanceComposition_logit]
  ring

/-- The full fiber over a binary state is its Apollonius ratio locus. -/
theorem distanceComposition_eq_iff (s : PuncturedPlane) (P : BinarySimplexPoint) :
    distanceComposition s = P ↔ ‖s.val‖ = P.odds * ‖1 - s.val‖ := by
  have hd : ‖1 - s.val‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr s.property.2.symm : (1 : ℂ) - s.val ≠ 0)
  constructor
  · intro h
    have ho := congrArg (fun Q : BinarySimplexPoint => Q.odds) h
    rw [distanceComposition_odds] at ho
    exact (div_eq_iff hd).mp ho
  · intro h
    apply binaryOdds_injective
    dsimp only
    rw [distanceComposition_odds]
    exact (div_eq_iff hd).mpr h

/-- The existing geometric level-set theorem is now a logit level-set theorem
of the constructed binary composition. -/
theorem distanceComposition_logit_eq_iff (s : PuncturedPlane) (c : ℝ) :
    (distanceComposition s).logit = c ↔
      ‖s.val‖ = Real.exp c * ‖1 - s.val‖ := by
  rw [distanceComposition_logit]
  simpa only [InfoGeometry.Apollonius.eta, crossRatio,
    InfoGeometry.Analysis.BipolarCrossRatioLog.eta,
    InfoGeometry.Analysis.BipolarCrossRatioLog.bipolarLog,
    Complex.log_re, InfoGeometry.Analysis.BipolarCrossRatioLog.crossRatio01] using
    InfoGeometry.Analysis.BipolarApolloniusReflectionMetric.eta_eq_iff_apollonius
      s.property c

theorem distanceComposition_fiber (s t : PuncturedPlane) :
    distanceComposition s = distanceComposition t ↔ eta s = eta t := by
  constructor
  · intro h
    simpa only [distanceComposition_logit] using
      congrArg (fun P : BinarySimplexPoint => P.logit) h
  · intro h
    apply binaryLogit_injective
    simpa only [distanceComposition_logit] using h

/-- The real open segment is a section of the distance composition. -/
def realSection (P : BinarySimplexPoint) : PuncturedPlane :=
  ⟨(P.p : ℂ), by
    constructor
    · intro h
      have hr := congrArg Complex.re h
      change P.p = 0 at hr
      exact (ne_of_gt P.hp0) hr
    · intro h
      have hr := congrArg Complex.re h
      change P.p = 1 at hr
      exact (ne_of_lt P.hp1) hr⟩

@[simp] theorem distanceComposition_realSection (P : BinarySimplexPoint) :
    distanceComposition (realSection P) = P := by
  apply binaryPoint_ext
  rw [distanceComposition_p]
  change ‖(P.p : ℂ)‖ / (‖(P.p : ℂ)‖ + ‖1 - (P.p : ℂ)‖) = P.p
  have h0 : ‖(P.p : ℂ)‖ = P.p := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.hp0]
  have h1 : ‖1 - (P.p : ℂ)‖ = 1 - P.p := by
    rw [show (1 : ℂ) - (P.p : ℂ) = ((1 - P.p : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos P.one_sub_p_pos]
  rw [h0, h1, show P.p + (1 - P.p) = 1 by ring, div_one]

theorem distanceComposition_surjective : Function.Surjective distanceComposition :=
  fun P => ⟨realSection P, distanceComposition_realSection P⟩

/-- The uniform state is the entire equidistant bisector fiber. -/
theorem distanceComposition_eq_jaynes_iff (s : PuncturedPlane) :
    distanceComposition s = jaynesPoint ↔ s.val.re = 1 / 2 := by
  rw [← eta_zero_iff_re_eq_half s]
  constructor
  · intro h
    have hl := congrArg (fun P : BinarySimplexPoint => P.logit) h
    simpa only [distanceComposition_logit, jaynes_logit_zero] using hl
  · intro h
    apply binaryLogit_injective
    simpa only [distanceComposition_logit, jaynes_logit_zero] using h

theorem distanceComposition_apollonianDistance (s t : PuncturedPlane) :
    apollonianDistance (distanceComposition s) (distanceComposition t) =
      |eta s - eta t| := by
  simp only [apollonianDistance, distanceComposition_logit]

theorem distanceComposition_aitchisonDistanceSq (s t : PuncturedPlane) :
    aitchisonDistanceSq (distanceComposition s) (distanceComposition t) =
      (eta s - eta t) ^ 2 / 2 := by
  rw [aitchison_distance_rapidity_sq, distanceComposition_rapidity,
    distanceComposition_rapidity]
  ring

/-- The same gap is the distance of the existing named metric on open binary
probabilities, rather than a replacement of the Euclidean subtype metric. -/
theorem distanceComposition_namedLogitDistance (s t : PuncturedPlane) :
    InfoGeometry.Physics.HilbertApollonianProjectiveBridge.apollonianDistance
      ⟨(distanceComposition s).p, (distanceComposition s).hp0,
        (distanceComposition s).hp1⟩
      ⟨(distanceComposition t).p, (distanceComposition t).hp0,
        (distanceComposition t).hp1⟩ = |eta s - eta t| := by
  rw [InfoGeometry.Physics.HilbertApollonianProjectiveBridge.apollonianDistance_eq_apollonianMetric]
  exact distanceComposition_apollonianDistance s t

/-- Squared-distance normalization is the self-perturbation of the constructed
distance composition in the existing Aitchison operation. -/
def squaredDistanceComposition (s : PuncturedPlane) : BinarySimplexPoint :=
  perturb (distanceComposition s) (distanceComposition s)

theorem squaredDistanceComposition_odds (s : PuncturedPlane) :
    (squaredDistanceComposition s).odds = ‖s.val‖ ^ 2 / ‖1 - s.val‖ ^ 2 := by
  change (perturb (distanceComposition s) (distanceComposition s)).odds = _
  rw [perturb_odds, distanceComposition_odds, ← div_pow, pow_two]

/-- This is the actual squared-distance probability formula, not just a
renaming of twice the logarithmic coordinate. -/
theorem squaredDistanceComposition_p (s : PuncturedPlane) :
    (squaredDistanceComposition s).p =
      ‖s.val‖ ^ 2 / (‖s.val‖ ^ 2 + ‖1 - s.val‖ ^ 2) := by
  let w : PositiveMeasure (Fin 2) ℝ :=
    { mass := fun i => distanceWeights s i ^ 2
      pos := fun i => sq_pos_of_pos ((distanceWeights s).pos i) }
  have h : squaredDistanceComposition s = binaryOfPositiveMeasure w := by
    apply binaryOdds_injective
    dsimp only
    rw [squaredDistanceComposition_odds, binaryOfPositiveMeasure_odds]
    rfl
  rw [h, binaryOfPositiveMeasure_p]
  rfl

theorem squaredDistanceComposition_logit (s : PuncturedPlane) :
    (squaredDistanceComposition s).logit = 2 * eta s := by
  change (perturb (distanceComposition s) (distanceComposition s)).logit = _
  rw [perturb_logit_additive, distanceComposition_logit]
  ring

theorem squaredDistanceComposition_rapidity (s : PuncturedPlane) :
    (squaredDistanceComposition s).rapidity = eta s := by
  rw [BinarySimplexPoint.rapidity, squaredDistanceComposition_logit]
  ring

theorem squaredDistanceComposition_eq_iff
    (s : PuncturedPlane) (P : BinarySimplexPoint) :
    squaredDistanceComposition s = P ↔
      ‖s.val‖ ^ 2 = P.odds * ‖1 - s.val‖ ^ 2 := by
  have hd : ‖1 - s.val‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr s.property.2.symm : (1 : ℂ) - s.val ≠ 0))
  constructor
  · intro h
    have ho := congrArg (fun Q : BinarySimplexPoint => Q.odds) h
    rw [squaredDistanceComposition_odds] at ho
    exact (div_eq_iff hd).mp ho
  · intro h
    apply binaryOdds_injective
    dsimp only
    rw [squaredDistanceComposition_odds]
    exact (div_eq_iff hd).mpr h

/-- Both conventions discard exactly the same angular information. -/
theorem squaredDistanceComposition_same_fibers (s t : PuncturedPlane) :
    squaredDistanceComposition s = squaredDistanceComposition t ↔
      distanceComposition s = distanceComposition t := by
  rw [distanceComposition_fiber]
  constructor
  · intro h
    simpa only [squaredDistanceComposition_rapidity] using
      congrArg (fun P : BinarySimplexPoint => P.rapidity) h
  · intro h
    apply binaryLogit_injective
    simp only [squaredDistanceComposition_logit, h]

theorem squaredDistanceComposition_apollonianDistance (s t : PuncturedPlane) :
    apollonianDistance (squaredDistanceComposition s) (squaredDistanceComposition t) =
      2 * |eta s - eta t| := by
  rw [apollonian_rapidity_relation, squaredDistanceComposition_rapidity,
    squaredDistanceComposition_rapidity]

theorem squaredDistanceComposition_aitchisonDistanceSq (s t : PuncturedPlane) :
    aitchisonDistanceSq (squaredDistanceComposition s) (squaredDistanceComposition t) =
      2 * (eta s - eta t) ^ 2 := by
  rw [aitchison_distance_rapidity_sq, squaredDistanceComposition_rapidity,
    squaredDistanceComposition_rapidity]

theorem squaredDistanceComposition_namedLogitDistance (s t : PuncturedPlane) :
    InfoGeometry.Physics.HilbertApollonianProjectiveBridge.apollonianDistance
      ⟨(squaredDistanceComposition s).p, (squaredDistanceComposition s).hp0,
        (squaredDistanceComposition s).hp1⟩
      ⟨(squaredDistanceComposition t).p, (squaredDistanceComposition t).hp0,
        (squaredDistanceComposition t).hp1⟩ = 2 * |eta s - eta t| := by
  rw [InfoGeometry.Physics.HilbertApollonianProjectiveBridge.apollonianDistance_eq_apollonianMetric]
  exact squaredDistanceComposition_apollonianDistance s t

end InfoGeometry.Canonical.ApolloniusAitchisonBridge
