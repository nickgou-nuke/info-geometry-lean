/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.SolderingRicciVielbeinBridge
import InfoGeometry.Physics.FisherKreinLorentz
import InfoGeometry.Canonical.ChiralEinsteinBridge
import InfoGeometry.Canonical.SouriauFisherRaoMetric
import InfoGeometry.Physics.PauliMomentumLinearEquivBridge
import InfoGeometry.Twistor.TwistorConstituentKinematics

/-!
# Fisher-Krein, soldering vielbein, and Einstein readouts

This module is the explicit finite bridge between three existing owners:

* `FisherKreinLorentz` supplies the `(-,+,+,+)` Fisher reflection;
* `SolderingSpinConnectionBogoliubov` supplies the `(+,-,-,-)` tetrad metric;
* `RicciMongeAmpere` and `ChiralEinsteinBridge` supply the pointwise Einstein
  tensor and isotropic source equation.

The sign is intentional: the Fisher-Krein reflection is the negative of the
soldering convention.  No identification of an arbitrary Fisher metric with a
spacetime metric is inferred; the split-vielbein calibration remains explicit.
-/

namespace InfoGeometry.Canonical.FisherKreinVielbeinEinsteinBridge

open InfoGeometry.Canonical.SolderingRicciVielbeinBridge
open InfoGeometry.Canonical.RicciMongeAmpere
open InfoGeometry.Canonical.ChiralEinsteinBridge
open InfoGeometry.Canonical.KaehlerGeometry
open InfoGeometry.Physics.FisherKreinLorentz
open InfoGeometry.Physics.SolderingSpinConnectionBogoliubov
open InfoGeometry.Physics.ChiralPoincareSouriauBridge
open InfoGeometry.Physics.LorentzChiralCuntzBridge
open InfoGeometry.Physics.PauliMomentumLinearEquivBridge
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwistorKinematicTensor
open InfoGeometry.Twistor.TwistorConstituentKinematics
open Matrix
open scoped BigOperators

/-- Coordinates of the complexified Pauli four-momentum in the order used by
the Fisher-Krein Lorentz form. -/
private def pauliFourMomentumCoordinates (P : FourMomentum) : Fin 4 → ℂ :=
  ![P.E, P.px, P.py, P.pz]

/-- The complex bilinear quadratic form induced by the repository's
`(-,+,+,+)` Fisher-Krein matrix. -/
def fisherKreinMomentumQuadratic (P : FourMomentum) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    (fisherKreinLorentz4 i j : ℂ) * pauliFourMomentumCoordinates P i *
      pauliFourMomentumCoordinates P j

/-- The Fisher-Krein quadratic form is the negative of the mostly-minus
Pauli/Minkowski Casimir, with the sign convention already fixed by this owner. -/
theorem fisherKreinMomentumQuadratic_eq_neg_minkowskiSq (P : FourMomentum) :
    fisherKreinMomentumQuadratic P = -minkowskiSq P := by
  simp [fisherKreinMomentumQuadratic, pauliFourMomentumCoordinates,
    fisherKreinLorentz4, fisherKreinReflect4, fisherUnit4,
    modularTimeCovector4, delta4, minkowskiSq, Fin.sum_univ_four]
  ring

/-- The four-momentum obtained from the sum of the two actual twistor
momentum operators through the existing Pauli linear equivalence. -/
noncomputable def twistorPairFourMomentum (Z W : Twistor4) : FourMomentum :=
  fourMomentumOfMatrix (momentum Z + momentum W)

/-- The Fisher-Krein quadratic readout of a two-constituent momentum operator
is the negative of its existing spinor-minor mass square. -/
theorem twistorPair_fisherKreinQuadratic_eq_neg_pairMassSq (Z W : Twistor4) :
    fisherKreinMomentumQuadratic (twistorPairFourMomentum Z W) =
      -((pairMassSq Z W : ℝ) : ℂ) := by
  rw [fisherKreinMomentumQuadratic_eq_neg_minkowskiSq,
    twistorPairFourMomentum, ← det_pauliMomentum,
    pauliMomentum_fourMomentumOfMatrix, pairMomentum_determinant]

/-- The real part of the Fisher-Krein quadratic readout is negative exactly
when the pair's lower-spinor minor is nonzero. The mass positivity comes from
the existing determinant theorem; no future-cone assertion is added here. -/
theorem twistorPair_fisherKrein_negative_iff (Z W : Twistor4) :
    Complex.re (fisherKreinMomentumQuadratic (twistorPairFourMomentum Z W)) < 0 ↔
      spinorMinor Z.2 W.2 ≠ 0 := by
  rw [twistorPair_fisherKreinQuadratic_eq_neg_pairMassSq]
  simp only [Complex.neg_re, Complex.ofReal_re]
  constructor
  · intro h
    apply (pairMassSq_pos_iff Z W).mp
    linarith
  · intro h
    have hm := (pairMassSq_pos_iff Z W).mpr h
    linarith

/-- The soldering reference metric is the opposite-sign Fisher-Krein
Lorentz readout. -/
theorem neg_referenceMetric_eq_fisherKreinLorentz4 :
    -referenceMetric = (Matrix.of fisherKreinLorentz4 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [referenceMetric, fisherKreinLorentz4, fisherKreinReflect4,
      fisherUnit4, modularTimeCovector4, delta4, eta4, tetradDiag,
      inducedMetric]; norm_num

/-- The unit soldering tetrad induces the opposite-sign Fisher-Krein metric. -/
theorem neg_unit_tetrad_inducedMetric_eq_fisherKreinLorentz4 :
    -inducedMetric (tetradDiag 1 1 1 1) =
      (Matrix.of fisherKreinLorentz4 : Matrix (Fin 4) (Fin 4) ℝ) := by
  exact neg_referenceMetric_eq_fisherKreinLorentz4

/-- The calibrated positive split leg has the Fisher-Krein time readout. -/
theorem solderingCalibration_plus_eq_fisherKrein_time
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {K : KaehlerInformationGeometry E} {x : E}
    (C : SolderingSplitMetricCalibration K x) :
    K.H.metric x C.ePlus C.ePlus = -fisherKreinLorentz4 0 0 := by
  rw [C.plus_eq_reference]
  have h := congrFun (congrFun neg_referenceMetric_eq_fisherKreinLorentz4 0) 0
  simp at h ⊢
  linarith

/-- The calibrated negative split leg has the Fisher-Krein first spatial
readout. -/
theorem solderingCalibration_minus_eq_fisherKrein_space
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {K : KaehlerInformationGeometry E} {x : E}
    (C : SolderingSplitMetricCalibration K x) :
    K.H.metric x C.eMinus C.eMinus = -fisherKreinLorentz4 1 1 := by
  rw [C.minus_eq_reference]
  have h := congrFun (congrFun neg_referenceMetric_eq_fisherKreinLorentz4 1) 1
  simp at h ⊢
  linarith

/-- The calibrated split legs are Fisher-Krein orthogonal. -/
theorem solderingCalibration_orthogonal_eq_fisherKrein_offdiag
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    {K : KaehlerInformationGeometry E} {x : E}
    (C : SolderingSplitMetricCalibration K x) :
    K.H.metric x C.ePlus C.eMinus = fisherKreinLorentz4 0 1 := by
  rw [C.orthogonal_eq_reference]
  have h := congrFun (congrFun neg_referenceMetric_eq_fisherKreinLorentz4 0) 1
  simp at h ⊢
  linarith

/-- A Fisher-Hessian metric identification supplies the soldering split
calibration from normalized positive and negative Fisher directions. -/
noncomputable def fisherHessian_to_solderingCalibration
    {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (D : InfoGeometry.Canonical.SouriauFisherRaoMetric.Data E)
    (K : KaehlerInformationGeometry E) (x : E)
    (ePlus eMinus : E)
    (hMetric : ∀ u v : E, K.H.metric x u v = D.fisherHessian u v)
    (hPlus : D.fisherHessian ePlus ePlus = 1)
    (hMinus : D.fisherHessian eMinus eMinus = -1)
    (hOrthogonal : D.fisherHessian ePlus eMinus = 0) :
    SolderingSplitMetricCalibration K x := by
  refine
    { ePlus := ePlus
      eMinus := eMinus
      plus_eq_reference := ?_
      minus_eq_reference := ?_
      orthogonal_eq_reference := ?_ }
  · rw [hMetric, hPlus]
    simp [referenceMetric, inducedMetric, tetradDiag, eta4]
  · rw [hMetric, hMinus]
    simp [referenceMetric, inducedMetric, tetradDiag, eta4]
  · rw [hMetric, hOrthogonal]
    simp [referenceMetric, inducedMetric, tetradDiag, eta4]

/-- Under Einstein-Kähler proportionality, transported calibrated split legs
retain the metric-proportional Einstein tensor readout. -/
theorem einsteinTensor_transport_calibrated_split
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (c : ℝ) (R : RicciTensor E) (K : KaehlerInformationGeometry E) (x : E)
    (scalar : ℝ) (C : SolderingSplitMetricCalibration K x)
    (Γ : SpinConnection K x C.toSplitVielbein)
    (hEin : IsEinsteinKaehlerAtWith c R K x) :
    einsteinTensorAt R K x scalar
        (Γ.transport C.toSplitVielbein.ePlus)
        (Γ.transport C.toSplitVielbein.eMinus) =
      (c - scalar / 2) * K.H.metric x
        (Γ.transport C.toSplitVielbein.ePlus)
        (Γ.transport C.toSplitVielbein.eMinus) := by
  exact einsteinTensor_transport_split_eq_metric_multiple
    c R K x scalar C.toSplitVielbein Γ hEin

end InfoGeometry.Canonical.FisherKreinVielbeinEinsteinBridge
