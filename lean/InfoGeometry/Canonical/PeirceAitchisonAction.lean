/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PeirceTangentParaHermitian
import InfoGeometry.OperatorAlgebra.PeirceSpine.TwoSheetRelativeLog
import InfoGeometry.Physics.FiniteRelativeModularOperator
import InfoGeometry.Physics.AitchisonRapidityApollonian
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Binary Aitchison perturbation acts on the actual Peirce tangent

For a binary composition `q`, use its existing odds ratio `r = q.odds` and
the existing two-sheet coefficient `r • P + (1 - P)`. Its native ring inverse
is certified by the two-sheet owner. Restricting the existing regular-bimodule
linear equivalence gives an automorphism of `MatrixGeometry.tangentSpace P`.

Aitchison perturbation becomes composition of these tangent automorphisms.
The positive and negative corners scale by `r` and `r⁻¹`; hence the action is
`((r+r⁻¹)/2) • X + ((r-r⁻¹)/2) • K X`. It preserves the actual `K`, trace
form, and alternating form constructed in `PeirceTangentParaHermitian`.

The coefficient is scalar-normalized, not asserted to be a trace-one density.
When `P` is a star projection, its genuine CFC logarithm acts by the log-odds
gap `q.logit = 2 * q.rapidity`. These statements concern full noncommutative
matrix tangents and conjugation by a positive-weight unit, not a unitary
modular time flow.
-/

noncomputable section

namespace InfoGeometry.Canonical.PeirceAitchisonAction

open Matrix
open InfoGeometry.Canonical.MatrixPeirceZorn.MatrixPeirce
open InfoGeometry.Canonical.MatrixPeirceZorn.MatrixGeometry
open InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeirceSpine.TwoSheetRelativeLog
open InfoGeometry.Physics.FiniteRelativeModularOperator
open InfoGeometry.Physics.AitchisonRapidityApollonian
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem cut_commutes_twoSheet (P : Mat n) (r : ℝ) :
    Commute P (twoSheet P r 1) := by
  change P * (r • P + (1 : ℝ) • (1 - P)) =
    (r • P + (1 : ℝ) • (1 - P)) * P
  simp only [one_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_one, one_mul]

private theorem cut_left_sandwich (P a b X : Mat n) (ha : Commute P a) :
    P * (a * X * b) = a * (P * X) * b := by
  calc
    _ = (P * a) * X * b := by noncomm_ring
    _ = (a * P) * X * b := by rw [ha.eq]
    _ = _ := by noncomm_ring

private theorem cut_right_sandwich (P a b X : Mat n) (hb : Commute P b) :
    (a * X * b) * P = a * (X * P) * b := by
  calc
    _ = a * X * (b * P) := by noncomm_ring
    _ = a * X * (P * b) := by rw [hb.eq.symm]
    _ = _ := by noncomm_ring

private theorem sandwich_mem_tangent (P a b X : Mat n)
    (ha : Commute P a) (hb : Commute P b) (hX : X ∈ tangentSpace P) :
    a * X * b ∈ tangentSpace P := by
  rw [mem_tangentSpace]
  rw [cut_left_sandwich P a b X ha, cut_right_sandwich P a b X hb,
    ← add_mul, ← mul_add, (mem_tangentSpace P X).mp hX]

/-- A private instantiation of the existing ambient bimodule equivalence;
its inverse is the native `Ring.inverse`, not an assumed inverse field. -/
private def sheetEquiv (P : Mat n) (hP : P * P = P) (r : ℝ) (hr : r ≠ 0) :
    Mat n ≃ₗ[ℂ] Mat n := by
  let a := twoSheet P r 1
  let D : RelativeModularData ℂ (Mat n) :=
    { rho := a, rhoInv := Ring.inverse a, sigma := a, sigmaInv := Ring.inverse a }
  have ha : IsUnit a := twoSheet_isUnit P hP r 1 hr one_ne_zero
  exact D.deltaEquiv
    ⟨Ring.inverse_mul_cancel a ha, Ring.mul_inverse_cancel a ha,
      Ring.inverse_mul_cancel a ha, Ring.mul_inverse_cancel a ha⟩

private theorem sheetEquiv_apply (P : Mat n) (hP : P * P = P)
    (r : ℝ) (hr : r ≠ 0) (X : Mat n) :
    sheetEquiv P hP r hr X =
      twoSheet P r 1 * X * Ring.inverse (twoSheet P r 1) := by
  change relativeModularOperator (R := ℂ) (twoSheet P r 1)
    (Ring.inverse (twoSheet P r 1)) X = _
  exact relativeModularOperator_apply _ _ _

private theorem sheetEquiv_symm_apply (P : Mat n) (hP : P * P = P)
    (r : ℝ) (hr : r ≠ 0) (X : Mat n) :
    (sheetEquiv P hP r hr).symm X =
      Ring.inverse (twoSheet P r 1) * X * twoSheet P r 1 := by
  change relativeModularOperator (R := ℂ) (Ring.inverse (twoSheet P r 1))
    (twoSheet P r 1) X = _
  exact relativeModularOperator_apply _ _ _

private theorem sheetEquiv_apply_explicit (P : Mat n) (hP : P * P = P)
    (r : ℝ) (hr : r ≠ 0) (X : Mat n) :
    sheetEquiv P hP r hr X = twoSheet P r 1 * X * twoSheet P r⁻¹ 1 := by
  rw [sheetEquiv_apply, twoSheet_inverse P hP r 1 hr one_ne_zero, inv_one]

private theorem sheetEquiv_symm_apply_explicit (P : Mat n) (hP : P * P = P)
    (r : ℝ) (hr : r ≠ 0) (X : Mat n) :
    (sheetEquiv P hP r hr).symm X = twoSheet P r⁻¹ 1 * X * twoSheet P r 1 := by
  rw [sheetEquiv_symm_apply, twoSheet_inverse P hP r 1 hr one_ne_zero, inv_one]

private theorem sheetEquiv_map_tangent (P : Mat n) (hP : P * P = P)
    (r : ℝ) (hr : r ≠ 0) :
    (tangentSpace P).map (sheetEquiv P hP r hr).toLinearMap = tangentSpace P := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change sheetEquiv P hP r hr Y ∈ tangentSpace P
    rw [sheetEquiv_apply_explicit]
    exact sandwich_mem_tangent P _ _ Y
      (cut_commutes_twoSheet P r) (cut_commutes_twoSheet P r⁻¹) hY
  · intro hX
    refine ⟨(sheetEquiv P hP r hr).symm X, ?_,
      (sheetEquiv P hP r hr).apply_symm_apply X⟩
    rw [sheetEquiv_symm_apply_explicit]
    exact sandwich_mem_tangent P _ _ X
      (cut_commutes_twoSheet P r⁻¹) (cut_commutes_twoSheet P r) hX

/-- Binary Aitchison odds act through the existing bimodule equivalence
restricted to the actual idempotent tangent. -/
def tangentAction (P : Mat n) (hP : P * P = P) (q : BinarySimplexPoint) :
    tangentSpace P ≃ₗ[ℂ] tangentSpace P :=
  (sheetEquiv P hP q.odds q.odds_pos.ne').ofSubmodules
    (tangentSpace P) (tangentSpace P)
    (sheetEquiv_map_tangent P hP q.odds q.odds_pos.ne')

@[simp] theorem tangentAction_val (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    (tangentAction P hP q X).val =
      twoSheet P q.odds 1 * X.val * Ring.inverse (twoSheet P q.odds 1) := by
  change sheetEquiv P hP q.odds q.odds_pos.ne' X.val = _
  exact sheetEquiv_apply P hP q.odds q.odds_pos.ne' X.val

theorem tangentAction_val_explicit (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    (tangentAction P hP q X).val =
      twoSheet P q.odds 1 * X.val * twoSheet P q.odds⁻¹ 1 := by
  rw [tangentAction_val, twoSheet_inverse P hP q.odds 1 q.odds_pos.ne' one_ne_zero,
    inv_one]

private theorem mixed_twoSheet_phi (P : Mat n) (hP : P * P = P)
    (r s : ℝ) (A C : Mat n) :
    twoSheet P r 1 * genPhi P A C * twoSheet P s 1 =
      r • conePlus P A + s • coneMinus P C := by
  simp only [twoSheet, genPhi, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  simp only [mul_sub, sub_mul, one_mul, mul_one,
    P_mul_conePlus hP, P_mul_coneMinus hP, conePlus_mul_P hP, coneMinus_mul_P hP,
    zero_mul, mul_zero, smul_zero, smul_sub, smul_add, smul_smul, one_smul]
  module

/-- The two arbitrary noncommutative corners have reciprocal odds weights. -/
theorem tangentAction_corners (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    (tangentAction P hP q X).val =
      q.odds • component10 P X.val + q.odds⁻¹ • component01 P X.val := by
  have hX : genPhi P X.val X.val = X.val := by
    exact ((tangent_iff_odd_decomposition P X.val hP).mp
      ((mem_tangentSpace P X.val).mp X.property)).symm
  rw [tangentAction_val_explicit]
  calc
    _ = twoSheet P q.odds 1 * genPhi P X.val X.val * twoSheet P q.odds⁻¹ 1 := by
      rw [hX]
    _ = _ := mixed_twoSheet_phi P hP q.odds q.odds⁻¹ X.val X.val

/-- The finite adjoint action is the hyperbolic combination generated by `K`.
Its boost parameter is log-odds, twice the binary rapidity convention. -/
theorem tangentAction_closedForm (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    tangentAction P hP q X =
      ((q.odds + q.odds⁻¹) / 2) • X +
        ((q.odds - q.odds⁻¹) / 2) • paraMap P hP X := by
  apply Subtype.ext
  change (tangentAction P hP q X).val =
    ((q.odds + q.odds⁻¹) / 2) • X.val +
      ((q.odds - q.odds⁻¹) / 2) • (paraMap P hP X).val
  rw [tangentAction_corners, paraMap_val]
  have hX : component10 P X.val + component01 P X.val = X.val := by
    exact ((tangent_iff_odd_decomposition P X.val hP).mp
      ((mem_tangentSpace P X.val).mp X.property)).symm
  calc
    _ = ((q.odds + q.odds⁻¹) / 2) • (component10 P X.val + component01 P X.val) +
        ((q.odds - q.odds⁻¹) / 2) • (component10 P X.val - component01 P X.val) := by
      module
    _ = _ := by rw [hX, ← commutator_eq_component10_sub_component01]

theorem tangentAction_positive (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) (hX : X ∈ positiveTangent P) :
    tangentAction P hP q X = q.odds • X := by
  rw [tangentAction_closedForm, paraMap_positive P hP X hX]
  module

theorem tangentAction_negative (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) (hX : X ∈ negativeTangent P) :
    tangentAction P hP q X = q.odds⁻¹ • X := by
  rw [tangentAction_closedForm, paraMap_negative P hP X hX]
  module

/-- The uniform binary composition acts as the identity on the whole tangent. -/
theorem tangentAction_jaynes (P : Mat n) (hP : P * P = P) :
    tangentAction P hP jaynesPoint = LinearEquiv.refl ℂ (tangentSpace P) := by
  apply LinearEquiv.ext
  intro X
  apply Subtype.ext
  change (tangentAction P hP jaynesPoint X).val = X.val
  simp only [tangentAction_val_explicit, jaynes_odds, inv_one, twoSheet_one,
    one_mul, mul_one]

/-- Aitchison perturbation is composition of actual tangent automorphisms.
The order in `LinearEquiv.trans` means first `q`, then `p`. -/
theorem tangentAction_perturb (P : Mat n) (hP : P * P = P)
    (p q : BinarySimplexPoint) :
    tangentAction P hP (perturb p q) =
      (tangentAction P hP q).trans (tangentAction P hP p) := by
  apply LinearEquiv.ext
  intro X
  apply Subtype.ext
  simp only [LinearEquiv.trans_apply, tangentAction_val_explicit, perturb_odds]
  calc
    _ = (twoSheet P p.odds 1 * twoSheet P q.odds 1) * X.val *
        (twoSheet P q.odds⁻¹ 1 * twoSheet P p.odds⁻¹ 1) := by
      simp only [twoSheet_mul P hP, one_mul, mul_inv_rev]
    _ = _ := by noncomm_ring

theorem tangentAction_commutes_paraMap (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    paraMap P hP (tangentAction P hP q X) =
      tangentAction P hP q (paraMap P hP X) := by
  apply Subtype.ext
  simp only [paraMap_val, tangentAction_val_explicit]
  rw [cut_left_sandwich P _ _ X.val (cut_commutes_twoSheet P q.odds),
    cut_right_sandwich P _ _ X.val (cut_commutes_twoSheet P q.odds⁻¹)]
  simp only [mul_sub, sub_mul]

/-- Conjugation preserves the neutral bilinear trace form on arbitrary tangent matrices. -/
theorem tangentAction_traceForm (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X Y : tangentSpace P) :
    traceForm P (tangentAction P hP q X) (tangentAction P hP q Y) =
      traceForm P X Y := by
  let a := twoSheet P q.odds 1
  let b := Ring.inverse a
  have ha : IsUnit a := twoSheet_isUnit P hP q.odds 1 q.odds_pos.ne' one_ne_zero
  have hba : b * a = 1 := Ring.inverse_mul_cancel a ha
  simp only [traceForm_apply, tangentAction_val]
  change trace ((a * X.val * b) * (a * Y.val * b)) = trace (X.val * Y.val)
  calc
    _ = trace (a * (X.val * Y.val) * b) := by
      congr 1
      calc
        _ = a * X.val * (b * a) * Y.val * b := by noncomm_ring
        _ = _ := by rw [hba]; simp only [mul_one, mul_assoc]
    _ = trace ((b * a) * (X.val * Y.val)) := trace_mul_cycle _ _ _
    _ = _ := by rw [hba, one_mul]

/-- The same action preserves the fundamental alternating form, with its fixed left-`K` sign. -/
theorem tangentAction_symplecticForm (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X Y : tangentSpace P) :
    symplecticForm P hP (tangentAction P hP q X) (tangentAction P hP q Y) =
      symplecticForm P hP X Y := by
  simp only [symplecticForm_apply, tangentAction_commutes_paraMap]
  exact tangentAction_traceForm P hP q (paraMap P hP X) Y

theorem tangentAction_realTraceForm (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X Y : tangentSpace P) :
    realTraceForm P (tangentAction P hP q X) (tangentAction P hP q Y) =
      realTraceForm P X Y :=
  congrArg Complex.re (tangentAction_traceForm P hP q X Y)

theorem tangentAction_realSymplecticForm (P : Mat n) (hP : P * P = P)
    (q : BinarySimplexPoint) (X Y : tangentSpace P) :
    realSymplecticForm P hP (tangentAction P hP q X) (tangentAction P hP q Y) =
      realSymplecticForm P hP X Y :=
  congrArg Complex.re (tangentAction_symplecticForm P hP q X Y)

/-- The genuine CFC log gap is binary log-odds on the full Peirce tangent.
The existing scalar theorem identifies this coefficient with twice rapidity. -/
theorem log_twoSheet_commutator (P : Mat n) (hP : IsStarProjection P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    CFC.log (twoSheet P q.odds 1) * X.val -
        X.val * CFC.log (twoSheet P q.odds 1) =
      q.logit • (paraMap P hP.isIdempotentElem.eq X).val := by
  have hlog : CFC.log (twoSheet P q.odds 1) = q.logit • P := by
    rw [CFC.log, cfc_twoSheet hP]
    simp only [twoSheet, Real.log_one, zero_smul, add_zero,
      BinarySimplexPoint.logit]
  rw [hlog, paraMap_val]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Surprisal has the opposite orientation from the operator logarithm. -/
theorem neg_log_twoSheet_commutator (P : Mat n) (hP : IsStarProjection P)
    (q : BinarySimplexPoint) (X : tangentSpace P) :
    (-CFC.log (twoSheet P q.odds 1)) * X.val -
        X.val * (-CFC.log (twoSheet P q.odds 1)) =
      (-q.logit) • (paraMap P hP.isIdempotentElem.eq X).val := by
  calc
    _ = -(CFC.log (twoSheet P q.odds 1) * X.val -
        X.val * CFC.log (twoSheet P q.odds 1)) := by noncomm_ring
    _ = -(q.logit • (paraMap P hP.isIdempotentElem.eq X).val) :=
      congrArg Neg.neg (log_twoSheet_commutator P hP q X)
    _ = _ := (neg_smul _ _).symm

end InfoGeometry.Canonical.PeirceAitchisonAction
