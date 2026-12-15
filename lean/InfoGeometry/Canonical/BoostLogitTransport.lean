/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.BipolarCayleyOccupation
import InfoGeometry.Canonical.ModularParaHyperkahlerBridge
import Mathlib.Algebra.Group.Action.Defs

/-!
# Positive null coordinates, Lorentz boosts, and binary logOdds transport

The existing reciprocal action on `Fin 2 → ℝ` is restricted to positive
coordinates. The linear change `(u,v) ↦ ((u+v)/2,(u-v)/2)` sends this
positive cone into the future timelike cone in a real Lorentz plane.

Normalizing the first null coordinate gives an interior binary probability.
The formula for its transport is derived from the reciprocal action; the
logOdds translation, including its factor two and sign, is then a theorem.
Common positive scaling is precisely the information lost by normalization.
-/

noncomputable section

namespace InfoGeometry.Canonical.BoostLogitTransport

open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Analysis.BipolarCayleyOccupation
open InfoGeometry.Canonical.ModularParaHyperkahlerBridge
open InfoGeometry.Canonical.ParaHyperkahlerPresymplecticBridge

/-- Positive components in a null basis. These represent timelike vectors,
not null vectors, after the Lorentz coordinate change. -/
abbrev PositiveNullCoordinates :=
  {w : Fin 2 → ℝ // 0 < w 0 ∧ 0 < w 1}

/-- Restriction of the repository's reciprocal null-coordinate action. -/
def boost (r : ℝ) (w : PositiveNullCoordinates) : PositiveNullCoordinates :=
  ⟨nullBoost r w.1, by
    constructor
    · change 0 < Real.exp r * w.1 0
      exact mul_pos (Real.exp_pos r) w.2.1
    · change 0 < Real.exp (-r) * w.1 1
      exact mul_pos (Real.exp_pos (-r)) w.2.2⟩

@[simp] theorem boost_zero (w : PositiveNullCoordinates) : boost 0 w = w := by
  apply Subtype.ext
  exact nullBoost_zero w.1

theorem boost_add (r s : ℝ) (w : PositiveNullCoordinates) :
    boost (r + s) w = boost r (boost s w) := by
  apply Subtype.ext
  exact (nullBoost_add r s w.1).symm

@[simp] theorem boost_neg (r : ℝ) (w : PositiveNullCoordinates) :
    boost (-r) (boost r w) = w := by
  rw [← boost_add, neg_add_cancel, boost_zero]

/-- The positive cone carries the actual additive rapidity action. -/
instance : AddAction ℝ PositiveNullCoordinates where
  vadd := boost
  zero_vadd := boost_zero
  add_vadd := boost_add

/-- The reciprocal action bundled as a native real linear equivalence. -/
def nullBoostLinearEquiv (r : ℝ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun := nullBoost r
  invFun := nullBoost (-r)
  left_inv := nullBoost_inverse r
  right_inv w := by
    simpa only [neg_neg] using nullBoost_inverse (-r) w
  map_add' x y := by
    funext i
    fin_cases i <;> simp [nullBoost, scalePlus, scaleMinus, mul_add]
  map_smul' c w := by
    funext i
    fin_cases i <;> simp [nullBoost, scalePlus, scaleMinus, smul_eq_mul] <;> ring

/-- Null components `(u,v)` become Lorentz coordinates `(t,x)`. -/
def minkowskiCoordinates : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun w := ![(w 0 + w 1) / 2, (w 0 - w 1) / 2]
  invFun v := ![v 0 + v 1, v 0 - v 1]
  left_inv w := by
    funext i
    fin_cases i <;> simp <;> ring
  right_inv v := by
    funext i
    fin_cases i <;> simp
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c w := by
    funext i
    fin_cases i <;> simp [smul_eq_mul] <;> ring

/-- Conjugate the reciprocal action by the null-to-Lorentz coordinate map. -/
def lorentzBoost (r : ℝ) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  (minkowskiCoordinates.symm.trans (nullBoostLinearEquiv r)).trans
    minkowskiCoordinates

theorem lorentzBoost_apply (r : ℝ) (v : Fin 2 → ℝ) :
    lorentzBoost r v =
      ![Real.cosh r * v 0 + Real.sinh r * v 1,
        Real.sinh r * v 0 + Real.cosh r * v 1] := by
  funext i
  fin_cases i <;>
    simp [lorentzBoost, minkowskiCoordinates, nullBoostLinearEquiv,
      nullBoost, scalePlus, scaleMinus, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- The real Lorentz quadratic form of signature `(+,−)`. -/
def minkowskiQuadratic (v : Fin 2 → ℝ) : ℝ := v 0 ^ 2 - v 1 ^ 2

theorem minkowskiQuadratic_coordinates (w : Fin 2 → ℝ) :
    minkowskiQuadratic (minkowskiCoordinates w) = w 0 * w 1 := by
  simp [minkowskiQuadratic, minkowskiCoordinates]
  ring

theorem lorentzBoost_preserves_quadratic (r : ℝ) (v : Fin 2 → ℝ) :
    minkowskiQuadratic (lorentzBoost r v) = minkowskiQuadratic v := by
  rw [lorentzBoost_apply]
  change (Real.cosh r * v 0 + Real.sinh r * v 1) ^ 2 -
    (Real.sinh r * v 0 + Real.cosh r * v 1) ^ 2 = v 0 ^ 2 - v 1 ^ 2
  calc
    _ = (Real.cosh r ^ 2 - Real.sinh r ^ 2) * (v 0 ^ 2 - v 1 ^ 2) := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, one_mul]

theorem coordinates_boost (r : ℝ) (w : PositiveNullCoordinates) :
    minkowskiCoordinates (boost r w).1 =
      lorentzBoost r (minkowskiCoordinates w.1) := by
  change minkowskiCoordinates (nullBoost r w.1) =
    minkowskiCoordinates
      (nullBoost r (minkowskiCoordinates.symm (minkowskiCoordinates w.1)))
  rw [minkowskiCoordinates.symm_apply_apply]

theorem coordinates_future_timelike (w : PositiveNullCoordinates) :
    0 < minkowskiCoordinates w.1 0 ∧
      0 < minkowskiQuadratic (minkowskiCoordinates w.1) := by
  constructor
  · change 0 < (w.1 0 + w.1 1) / 2
    exact div_pos (add_pos w.2.1 w.2.2) (by norm_num)
  · rw [minkowskiQuadratic_coordinates]
    exact mul_pos w.2.1 w.2.2

/-- The first coordinate divided by total positive null weight. -/
def normalize (w : PositiveNullCoordinates) : ℝ := w.1 0 / (w.1 0 + w.1 1)

theorem normalize_mem_Ioo (w : PositiveNullCoordinates) :
    normalize w ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs : 0 < w.1 0 + w.1 1 := add_pos w.2.1 w.2.2
  refine ⟨div_pos w.2.1 hs, ?_⟩
  change w.1 0 / (w.1 0 + w.1 1) < 1
  apply (div_lt_iff₀ hs).2
  linarith [w.2.2]

theorem one_sub_normalize (w : PositiveNullCoordinates) :
    1 - normalize w = w.1 1 / (w.1 0 + w.1 1) := by
  unfold normalize
  field_simp [ne_of_gt (add_pos w.2.1 w.2.2)]
  ring

theorem normalize_odds (w : PositiveNullCoordinates) :
    normalize w / (1 - normalize w) = w.1 0 / w.1 1 := by
  rw [one_sub_normalize]
  unfold normalize
  exact div_div_div_cancel_right₀ (ne_of_gt (add_pos w.2.1 w.2.2)) _ _

theorem logit_normalize (w : PositiveNullCoordinates) :
    logOdds (normalize w) = Real.log (w.1 0) - Real.log (w.1 1) := by
  rw [logOdds, normalize_odds, Real.log_div (ne_of_gt w.2.1) (ne_of_gt w.2.2)]

/-- Normalization forgets exactly a common positive scale. -/
theorem normalize_eq_iff_positive_scale (w v : PositiveNullCoordinates) :
    normalize w = normalize v ↔
      ∃ c : ℝ, 0 < c ∧ v.1 = c • w.1 := by
  constructor
  · intro h
    have hc : 0 < v.1 0 / w.1 0 := div_pos v.2.1 w.2.1
    refine ⟨v.1 0 / w.1 0, hc, ?_⟩
    have hw : w.1 0 + w.1 1 ≠ 0 := ne_of_gt (add_pos w.2.1 w.2.2)
    have hv : v.1 0 + v.1 1 ≠ 0 := ne_of_gt (add_pos v.2.1 v.2.2)
    have hcross := (div_eq_div_iff hw hv).mp h
    funext i
    fin_cases i
    · change v.1 0 = (v.1 0 / w.1 0) * w.1 0
      field_simp [ne_of_gt w.2.1]
    · change v.1 1 = (v.1 0 / w.1 0) * w.1 1
      field_simp [ne_of_gt w.2.1]
      nlinarith only [hcross]
  · rintro ⟨c, hc, h⟩
    unfold normalize
    rw [h]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- Positive rapidity scales the first null component upward, hence adds
`2*r` to the logOdds. -/
theorem logit_normalize_boost (r : ℝ) (w : PositiveNullCoordinates) :
    logOdds (normalize (boost r w)) = logOdds (normalize w) + 2 * r := by
  rw [logit_normalize, logit_normalize]
  change Real.log (Real.exp r * w.1 0) - Real.log (Real.exp (-r) * w.1 1) =
    Real.log (w.1 0) - Real.log (w.1 1) + 2 * r
  rw [Real.log_mul (Real.exp_ne_zero r) (ne_of_gt w.2.1),
    Real.log_mul (Real.exp_ne_zero (-r)) (ne_of_gt w.2.2),
    Real.log_exp, Real.log_exp]
  ring

theorem normalize_boost_eq_logistic (r : ℝ) (w : PositiveNullCoordinates) :
    normalize (boost r w) = logistic (logOdds (normalize w) + 2 * r) := by
  calc
    normalize (boost r w) = logistic (logOdds (normalize (boost r w))) :=
      (logistic_logOdds (normalize_mem_Ioo (boost r w)).1
        (normalize_mem_Ioo (boost r w)).2).symm
    _ = _ := congrArg logistic (logit_normalize_boost r w)

/-- The unit-total representative of an interior binary probability. -/
def binaryWeights (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) : PositiveNullCoordinates :=
  ⟨![p, 1 - p], ⟨hp.1, sub_pos.mpr hp.2⟩⟩

@[simp] theorem normalize_binaryWeights (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    normalize (binaryWeights p hp) = p := by
  change p / (p + (1 - p)) = p
  rw [show p + (1 - p) = 1 by ring, div_one]

/-- Normalize the reciprocal boost of the binary weights `(p,1-p)`. -/
def transport (r p : ℝ) : ℝ :=
  Real.exp r * p / (Real.exp r * p + Real.exp (-r) * (1 - p))

theorem transport_eq_normalize (r p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    transport r p = normalize (boost r (binaryWeights p hp)) := rfl

theorem transport_mem_Ioo (r p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    transport r p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [transport_eq_normalize r p hp]
  exact normalize_mem_Ioo _

theorem logit_transport (r p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    logOdds (transport r p) = logOdds p + 2 * r := by
  rw [transport_eq_normalize r p hp, logit_normalize_boost, normalize_binaryWeights]

theorem transport_eq_logistic (r p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    transport r p = logistic (logOdds p + 2 * r) := by
  rw [transport_eq_normalize r p hp, normalize_boost_eq_logistic,
    normalize_binaryWeights]

/-- Normalization intertwines the cone action and probability transport. -/
theorem normalize_boost (r : ℝ) (w : PositiveNullCoordinates) :
    normalize (boost r w) = transport r (normalize w) := by
  rw [normalize_boost_eq_logistic,
    transport_eq_logistic r (normalize w) (normalize_mem_Ioo w)]

@[simp] theorem transport_zero (p : ℝ) : transport 0 p = p := by
  unfold transport
  simp only [Real.exp_zero, neg_zero, one_mul]
  rw [show p + (1 - p) = 1 by ring, div_one]

theorem transport_add (r s p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    transport (r + s) p = transport r (transport s p) := by
  rw [transport_eq_logistic (r + s) p hp,
    transport_eq_logistic r (transport s p) (transport_mem_Ioo s p hp),
    logit_transport s p hp]
  congr 1
  ring

@[simp] theorem transport_neg (r p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    transport (-r) (transport r p) = p := by
  rw [← transport_add (-r) r p hp, neg_add_cancel, transport_zero]

/-- The endpoint probabilities uniquely determine the applied rapidity. -/
theorem transport_eq_iff (r p q : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    transport r p = q ↔ r = (logOdds q - logOdds p) / 2 := by
  constructor
  · intro h
    have hh := congrArg logOdds h
    rw [logit_transport r p hp] at hh
    linarith
  · intro h
    rw [transport_eq_logistic r p hp, h]
    have harg : logOdds p + 2 * ((logOdds q - logOdds p) / 2) = logOdds q := by ring
    rw [harg, logistic_logOdds hq.1 hq.2]

end InfoGeometry.Canonical.BoostLogitTransport
