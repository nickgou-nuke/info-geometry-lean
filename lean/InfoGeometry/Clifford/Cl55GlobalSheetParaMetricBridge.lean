/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55ParaKahlerMetric
import InfoGeometry.Clifford.Cl55RealSplitPinAction
import InfoGeometry.Clifford.PositivePhaseMetricBridge
set_option autoImplicit false

/-!
# The negative volume, sheet Pin action, and positive para metric

The existing five-negative-generator product `R_T` squares to `-1` in the
native `Cl55`. It commutes with the negative generators and anticommutes
with the positive generators, so it is not central in the full algebra.

Its existing Pin lift acts on `V55` as the generalized-metric sign
involution. This action, composed with the para-complex involution in the
positive order, realizes the existing real complex phase. The neutral polar,
the positive generalized metric, and the skew form retain their distinct
roles and their existing normalization. Arbitrary orthogonal transformations
transport the chosen sign operator and metric together.

These are finite algebraic statements. The complex Clifford element `R_T`
and the complex endomorphism of `V55` are different carriers; no identification
between those two operators, global holonomy, or manifold structure is made.
-/

noncomputable section

namespace InfoGeometry.Clifford.Cl55GlobalSheetParaMetricBridge

open Clifford55 Cl55ParaKahlerMetric ParaKahler55SUSYClosure
open NeutralPhaseSpaceCore PhaseSpaceGeneralizedMetric
open PhaseSpaceGeneralizedMetric.GeneralizedMetricDatum
open Cl55NeutralHyperbolicIsometry (neutralToV55)

/-- The existing Pin element is the existing negative Clifford volume. -/
theorem globalSheetPin_coe_eq_R_T : (globalSheetPin : Cl55) = R_T := by
  exact globalSheetPin_coe

private theorem negativeGenerators_anticomm {i j : Fin 5} (hij : i ≠ j) :
    ι55 (f_neg i) * ι55 (f_neg j) = -(ι55 (f_neg j) * ι55 (f_neg i)) :=
  CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q55)
    (f_neg_isOrtho_of_ne hij)

private theorem negativePair_sq (i j : Fin 5) (hij : i ≠ j) :
    (ι55 (f_neg i) * ι55 (f_neg j)) ^ 2 = -1 := by
  calc
    (ι55 (f_neg i) * ι55 (f_neg j)) ^ 2 =
        ι55 (f_neg i) * (ι55 (f_neg j) * ι55 (f_neg i)) * ι55 (f_neg j) := by
          noncomm_ring
    _ = ι55 (f_neg i) * (-(ι55 (f_neg i) * ι55 (f_neg j))) * ι55 (f_neg j) := by
          rw [negativeGenerators_anticomm (Ne.symm hij)]
    _ = -(ι55 (f_neg i) * ι55 (f_neg i)) *
        (ι55 (f_neg j) * ι55 (f_neg j)) := by noncomm_ring
    _ = -1 := by rw [f_neg_mul_self, f_neg_mul_self]; simp

private theorem negativePair_commutes_generator (i j k : Fin 5)
    (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (ι55 (f_neg i) * ι55 (f_neg j)) (ι55 (f_neg k)) := by
  change (ι55 (f_neg i) * ι55 (f_neg j)) * ι55 (f_neg k) =
    ι55 (f_neg k) * (ι55 (f_neg i) * ι55 (f_neg j))
  calc
    (ι55 (f_neg i) * ι55 (f_neg j)) * ι55 (f_neg k) =
        ι55 (f_neg i) * (ι55 (f_neg j) * ι55 (f_neg k)) := by rw [mul_assoc]
    _ = ι55 (f_neg i) * (-(ι55 (f_neg k) * ι55 (f_neg j))) := by
          rw [negativeGenerators_anticomm hjk]
    _ = -(ι55 (f_neg i) * ι55 (f_neg k)) * ι55 (f_neg j) := by noncomm_ring
    _ = -(-(ι55 (f_neg k) * ι55 (f_neg i))) * ι55 (f_neg j) := by
          rw [negativeGenerators_anticomm hik]
    _ = ι55 (f_neg k) * (ι55 (f_neg i) * ι55 (f_neg j)) := by noncomm_ring

/-- Five pairwise orthogonal negative generators give an actual square-minus-one
element of the native split Clifford algebra. -/
theorem R_T_sq : R_T ^ 2 = (-1 : Cl55) := by
  let a : Cl55 := ι55 (f_neg 0) * ι55 (f_neg 1)
  let b : Cl55 := ι55 (f_neg 2) * ι55 (f_neg 3)
  let c : Cl55 := ι55 (f_neg 4)
  have ha : a ^ 2 = -1 := negativePair_sq 0 1 (by decide)
  have hb : b ^ 2 = -1 := negativePair_sq 2 3 (by decide)
  have hc : c ^ 2 = -1 := f_neg_sq 4
  have hab : Commute a b :=
    (negativePair_commutes_generator 0 1 2 (by decide) (by decide)).mul_right
      (negativePair_commutes_generator 0 1 3 (by decide) (by decide))
  have hac : Commute a c :=
    negativePair_commutes_generator 0 1 4 (by decide) (by decide)
  have hbc : Commute b c :=
    negativePair_commutes_generator 2 3 4 (by decide) (by decide)
  have hR : R_T = (a * b) * c := by
    dsimp [R_T, a, b, c]
    noncomm_ring
  rw [hR, (hac.mul_left hbc).mul_pow, hab.mul_pow, ha, hb, hc]
  norm_num

/-- The negative five-volume is odd under the native grade involution. -/
theorem R_T_involute : CliffordAlgebra.involute R_T = -R_T := by
  simp only [R_T, map_mul, CliffordAlgebra.involute_ι]
  noncomm_ring

private theorem pinToUnits_globalSheetPin_coe_eq_R_T :
    (pinToUnits globalSheetPin : Cl55) = R_T := by
  change (globalSheetPin : Cl55) = R_T
  exact globalSheetPin_coe_eq_R_T

/-- The Clifford intertwining law retains the odd sign of the Pin lift. -/
theorem R_T_vector_intertwining (v : V55) :
    R_T * ι55 v = -ι55 (globalSheetReflection v) * R_T := by
  have h := congrArg (fun z : Cl55 => z * (pinToUnits globalSheetPin : Cl55))
    (pinTwistedAdj_globalSheetPin v)
  have hinv :
      (↑((pinToUnits globalSheetPin)⁻¹) : Cl55) *
        (pinToUnits globalSheetPin : Cl55) = 1 :=
    Units.inv_mul (pinToUnits globalSheetPin)
  simp only [pinTwistedAdj, mul_assoc, hinv, mul_one] at h
  rw [pinToUnits_globalSheetPin_coe_eq_R_T, R_T_involute] at h
  simpa only [neg_mul, neg_neg] using congrArg (fun z : Cl55 => -z) h

/-- `R_T` is central relative to each negative Clifford generator. -/
theorem R_T_commutes_negative_generator (i : Fin 5) :
    Commute R_T (ι55 (f_neg i)) := by
  change R_T * ι55 (f_neg i) = ι55 (f_neg i) * R_T
  simpa only [globalSheetReflection_apply_f_neg, map_neg, neg_neg] using
    R_T_vector_intertwining (f_neg i)

/-- The same element anticommutes with every positive Clifford generator. -/
theorem R_T_anticommutes_positive_generator (i : Fin 5) :
    R_T * ι55 (e_pos i) = -(ι55 (e_pos i) * R_T) := by
  simpa only [globalSheetReflection_apply_e_pos, neg_mul] using
    R_T_vector_intertwining (e_pos i)

/-- The anticommutation is nontrivial: it is not also a commutation relation. -/
theorem R_T_not_commutes_positive_generator (i : Fin 5) :
    ¬ Commute R_T (ι55 (e_pos i)) := by
  intro h
  have hneg : ι55 (e_pos i) * R_T = -(ι55 (e_pos i) * R_T) :=
    h.eq.symm.trans (R_T_anticommutes_positive_generator i)
  have hunit : R_T * (-R_T) = (1 : Cl55) := by
    rw [mul_neg, ← pow_two, R_T_sq]
    simp
  have he := congrArg (fun z : Cl55 => z * (-R_T)) hneg
  have he' : ι55 (e_pos i) = -ι55 (e_pos i) := by
    simpa only [neg_mul, mul_assoc, hunit, mul_one] using he
  have hv : e_pos i = -e_pos i :=
    ι55_injective (by simpa only [map_neg] using he')
  have hi := congrArg (fun v : V55 => v.1 i) hv
  norm_num [e_pos] at hi

/-- A complex phase in the negative sector is not a scalar central phase in Cl55. -/
theorem R_T_not_mem_center : R_T ∉ Subalgebra.center ℝ Cl55 := by
  intro h
  apply R_T_not_commutes_positive_generator 0
  exact (Subalgebra.mem_center_iff.mp h (ι55 (e_pos 0))).symm

/-- The native sheet Pin action is the transported positive-metric polarization. -/
theorem neutralToV55_polarization_eq_globalSheet
    (X : PhaseSpaceCarrier (Fin 5 → ℝ)) :
    neutralToV55 ((ofMetric euclideanMetric).polarization X) =
      pinTwistedAction globalSheetPin (neutralToV55 X) := by
  rw [neutralToV55_polarization,
    pinTwistedAction_globalSheetPin_eq_globalSheetReflection]
  rfl

/-- The positive generalized metric is the neutral polar paired with the
twisted action of the actual five-negative-generator Pin element. -/
theorem positiveMetric_eq_polar_globalSheet (u v : V55) :
    positiveMetric u v =
      Q55.polarBilin u (pinTwistedAction globalSheetPin v) := by
  rw [pinTwistedAction_globalSheetPin_eq_globalSheetReflection]
  exact positiveMetric_eq_polar_sign u v

/-- The same statement uses the corrected real split-Pin carrier retaining
both positive and negative normalized reflection generators. -/
theorem positiveMetric_eq_polar_realSplitGlobalSheet (u v : V55) :
    positiveMetric u v =
      Q55.polarBilin u (realSplitPinTwistedAction globalSheetRealSplitPin v) := by
  rw [realSplitPinTwistedAction_globalSheet_eq_globalSheetReflection]
  exact positiveMetric_eq_polar_sign u v

/-- The sheet isometry and the para-complex anti-isometry anticommute. -/
theorem globalSheet_para_anticommute (v : V55) :
    pinTwistedAction globalSheetPin (paraKahlerK v) =
      -paraKahlerK (pinTwistedAction globalSheetPin v) := by
  rw [pinTwistedAction_globalSheetPin_eq_globalSheetReflection]
  change globalSheetReflection (paraKahlerK v) =
    -paraKahlerK (globalSheetReflection v)
  apply Prod.ext <;> simp [globalSheetReflection, paraKahlerK, fst55, snd55]

/-- In the order yielding a positive right-slot symplectic contraction,
the para involution followed by the Pin sheet action is complex. -/
theorem globalSheet_para_sq :
    (pinTwistedAction globalSheetPin * paraKahlerK) ^ 2 =
      (-1 : Module.End ℝ V55) := by
  rw [pow_two, pinTwistedAction_globalSheetPin_eq_globalSheetReflection]
  apply LinearMap.ext
  intro v
  change globalSheetReflection (paraKahlerK
    (globalSheetReflection (paraKahlerK v))) = -v
  apply Prod.ext <;> simp [globalSheetReflection, paraKahlerK, fst55, snd55]

/-- This complex endomorphism is the transport of the already owned positive
phase, including its order and sign. -/
theorem positiveComplex_transport_globalSheet
    (X : PhaseSpaceCarrier (Fin 5 → ℝ)) :
    neutralToV55 (PositivePhaseMetricBridge.positiveComplex euclideanMetric X) =
      pinTwistedAction globalSheetPin (paraKahlerK (neutralToV55 X)) := by
  rw [PositivePhaseMetricBridge.positiveComplex, LinearMap.neg_apply,
    map_neg, neutralToV55_phase,
    pinTwistedAction_globalSheetPin_eq_globalSheetReflection]
  change (-( -(neutralToV55 X).2, (neutralToV55 X).1)) =
    globalSheetReflection (paraKahlerK (neutralToV55 X))
  apply Prod.ext <;> simp [globalSheetReflection, paraKahlerK, fst55, snd55]

/-- The native skew form and the positive Pin/para phase recover the positive
generalized metric, rather than the indefinite polar. -/
theorem diagonalOmega_globalSheet_para (u v : V55) :
    diagonalOmega u (pinTwistedAction globalSheetPin (paraKahlerK v)) =
      positiveMetric u v := by
  obtain ⟨X, rfl⟩ := neutralToV55.surjective u
  obtain ⟨Y, rfl⟩ := neutralToV55.surjective v
  rw [← positiveComplex_transport_globalSheet Y,
    diagonalOmega_transport, positiveMetric_transport]
  exact congrArg
    (fun B : LinearMap.BilinForm ℝ (PhaseSpaceCarrier (Fin 5 → ℝ)) => B X Y)
    (PositivePhaseMetricBridge.omega_positiveComplex_metric euclideanMetric)

/-- Orthogonal covariance transports the selected Pin sign operator together
with the positive metric; arbitrary isometries need not fix that operator. -/
theorem positiveMetric_isometry_transport_globalSheet
    (e : Q55.IsometryEquiv Q55) (u v : V55) :
    positiveMetric (e.symm u) (e.symm v) =
      Q55.polarBilin u (e (pinTwistedAction globalSheetPin (e.symm v))) := by
  rw [positiveMetric_eq_polar_globalSheet]
  let w := pinTwistedAction globalSheetPin (e.symm v)
  have h : Q55.polarBilin (e (e.symm u)) (e w) =
      Q55.polarBilin (e.symm u) w := by
    change Q55 (e (e.symm u) + e w) - Q55 (e (e.symm u)) - Q55 (e w) = _
    rw [← map_add, e.map_app, e.map_app, e.map_app]
    rfl
  simpa [w] using h.symm

end InfoGeometry.Clifford.Cl55GlobalSheetParaMetricBridge
