/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.IndexedArnoldKZComplex
import InfoGeometry.Projective.CrossRatioMobiusInvariant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Logarithmic differentiation of the projective cross ratio

On an ordered configuration, each Arnold form changes by two endpoint
terms in a new affine chart. Their alternating sum descends through a
fixed Möbius coordinate change. The derivative along four moving curves
identifies that sum with the logarithmic derivative of the cross ratio.
The proof works without a global branch of the logarithm.
-/

noncomputable section

namespace InfoGeometry.Canonical.ArnoldCrossRatioDescent

open InfoGeometry.Canonical.IndexedArnoldKZComplex
open InfoGeometry.Projective

section Algebra

variable {K : Type*} [Field K] {n : ℕ}

theorem dlogForm_eq_div (z : Conf n K) (v : Fin n → K) (i j : Fin n) :
    dlogForm z v i j = (v i - v j) / (z.val i - z.val j) := by
  simp [dlogForm, dlogCoefficient, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The fixed fractional-linear map sends separated points away from its pole
to another injective configuration. -/
def mapConf (T : MobiusMap K) (z : Conf n K) (h : ∀ i, leftGauge T (z.val i) ≠ 0) :
    Conf n K :=
  ⟨mobiusComp T z.val, by
    intro i j he
    by_contra hij
    exact projectiveAction_sub_ne_zero T _ _ (h i) (h j)
      (dlog_denominator_ne_zero z hij) (sub_eq_zero.mpr he)⟩

/-- The pointwise derivative factor for the fixed coordinate change. -/
def mapTangent (T : MobiusMap K) (z : Conf n K) (v : Fin n → K) : Fin n → K :=
  fun i => (T.α * T.δ - T.β * T.γ) / (leftGauge T (z.val i)) ^ 2 * v i

/-- Each of the two endpoints contributes one chart correction. -/
theorem dlogForm_mobius (T : MobiusMap K) (z : Conf n K)
    (h : ∀ i, leftGauge T (z.val i) ≠ 0) (v : Fin n → K) {i j : Fin n} (hij : i ≠ j) :
    dlogForm (mapConf T z h) (mapTangent T z v) i j =
      dlogForm z v i j - T.γ * v i / leftGauge T (z.val i) -
        T.γ * v j / leftGauge T (z.val j) := by
  rw [dlogForm_eq_div, dlogForm_eq_div]
  dsimp only [mapConf, mapTangent, mobiusComp]
  rw [projectiveAction_sub T _ _ (h i) (h j)]
  have hd := dlog_denominator_ne_zero z hij
  field_simp [T.det_ne_zero, h i, h j, hd]
  unfold leftGauge
  ring

/-- The signs follow the numerator and denominator of the repository's cross ratio. -/
def crossRatioDlog (z : Conf 4 K) (v : Fin 4 → K) : K :=
  dlogForm z v 0 1 + dlogForm z v 2 3 - dlogForm z v 0 2 - dlogForm z v 1 3

/-- Each endpoint occurs once with either sign, so all chart terms cancel. -/
theorem crossRatioDlog_mobius (T : MobiusMap K) (z : Conf 4 K)
    (h : ∀ i, leftGauge T (z.val i) ≠ 0) (v : Fin 4 → K) :
    crossRatioDlog (mapConf T z h) (mapTangent T z v) = crossRatioDlog z v := by
  unfold crossRatioDlog
  rw [dlogForm_mobius T z h v (show (0 : Fin 4) ≠ 1 by decide),
    dlogForm_mobius T z h v (show (2 : Fin 4) ≠ 3 by decide),
    dlogForm_mobius T z h v (show (0 : Fin 4) ≠ 2 by decide),
    dlogForm_mobius T z h v (show (1 : Fin 4) ≠ 3 by decide)]
  ring

private theorem quotient_factorization {a b c d : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (u v w r : K) :
    ((u * b + a * v) * (c * d) - (a * b) * (w * d + c * r)) / (c * d) ^ 2 =
      (a * b / (c * d)) * (u / a + v / b - w / c - r / d) := by
  field_simp [ha, hb, hc, hd]
  ring

end Algebra

section Calculus

variable {K : Type*} [NontriviallyNormedField K]

theorem hasDerivAt_projectiveAction (T : MobiusMap K) {x : K} (h : leftGauge T x ≠ 0) :
    HasDerivAt (projectiveAction T)
      ((T.α * T.δ - T.β * T.γ) / (leftGauge T x) ^ 2) x := by
  have hx : HasDerivAt (fun z : K => z) 1 x := hasDerivAt_id x
  have hn := (hx.const_mul T.α).add_const T.β
  have hd := (hx.const_mul T.γ).add_const T.δ
  refine (hn.fun_div hd h).congr_deriv ?_
  unfold leftGauge
  ring

/-- The algebraic tangent formula is the actual pushforward of curve velocities. -/
theorem hasDerivAt_mapTangent {n : ℕ} (T : MobiusMap K) (f : Fin n → K → K)
    (v : Fin n → K) (t : K) (hf : ∀ i, HasDerivAt (f i) (v i) t)
    (hz : Function.Injective (fun i => f i t)) (h : ∀ i, leftGauge T (f i t) ≠ 0)
    (i : Fin n) :
    HasDerivAt (fun s => projectiveAction T (f i s))
      (mapTangent T (⟨fun j => f j t, hz⟩ : Conf n K) v i) t :=
  (hasDerivAt_projectiveAction T (h i)).comp t (hf i)

/-- Four independently moving affine points, distinct at the evaluation parameter. -/
theorem hasDerivAt_crossRatio_four_curves (f : Fin 4 → K → K) (v : Fin 4 → K)
    (t : K) (hf : ∀ i, HasDerivAt (f i) (v i) t)
    (hz : Function.Injective (fun i => f i t)) :
    HasDerivAt (fun s => crossRatio (f 0 s) (f 1 s) (f 2 s) (f 3 s))
      (crossRatio (f 0 t) (f 1 t) (f 2 t) (f 3 t) *
        crossRatioDlog ⟨fun i => f i t, hz⟩ v) t := by
  have hne (i j : Fin 4) (h : i ≠ j) : f i t - f j t ≠ 0 :=
    sub_ne_zero.mpr (fun he => h (hz he))
  have h01 := hne 0 1 (by decide)
  have h23 := hne 2 3 (by decide)
  have h02 := hne 0 2 (by decide)
  have h13 := hne 1 3 (by decide)
  have hn := ((hf 0).fun_sub (hf 1)).fun_mul ((hf 2).fun_sub (hf 3))
  have hd := ((hf 0).fun_sub (hf 2)).fun_mul ((hf 1).fun_sub (hf 3))
  refine (hn.fun_div hd (mul_ne_zero h02 h13)).congr_deriv ?_
  simpa only [crossRatioDlog, dlogForm, dlogCoefficient, smul_eq_mul, crossRatio,
    div_eq_mul_inv, one_mul, mul_comm, mul_left_comm, mul_assoc] using
    quotient_factorization h01 h23 h02 h13 (v 0 - v 1) (v 2 - v 3) (v 0 - v 2) (v 1 - v 3)

/-- Dividing by the nonvanishing cross ratio recovers its branch-free dlog. -/
theorem deriv_crossRatio_div_crossRatio (f : Fin 4 → K → K) (v : Fin 4 → K)
    (t : K) (hf : ∀ i, HasDerivAt (f i) (v i) t)
    (hz : Function.Injective (fun i => f i t)) :
    deriv (fun s => crossRatio (f 0 s) (f 1 s) (f 2 s) (f 3 s)) t /
      crossRatio (f 0 t) (f 1 t) (f 2 t) (f 3 t) = crossRatioDlog ⟨fun i => f i t, hz⟩ v := by
  have hne (i j : Fin 4) (h : i ≠ j) : f i t - f j t ≠ 0 :=
    sub_ne_zero.mpr (fun he => h (hz he))
  rw [(hasDerivAt_crossRatio_four_curves f v t hf hz).deriv]
  exact mul_div_cancel_left₀ _ (crossRatio_ne_zero_of_separated (hne 0 1 (by decide))
    (hne 2 3 (by decide)) (hne 0 2 (by decide)) (hne 1 3 (by decide)))

end Calculus

end InfoGeometry.Canonical.ArnoldCrossRatioDescent
