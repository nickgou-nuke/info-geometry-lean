/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.LorentzBoostMinkowski
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Forward-tube scalar mass-shell kernel: exact finite covariance contract

With signature (+---), take the lower forward tube `z = x - i y` and the
positive-frequency character `exp(-i p·z)`. Its real exponent is `-p·y`,
which is the damping sign for future-timelike positive-energy `p,y`.
The opposite sign `exp(+i p·z)` grows on this tube in this convention.

This owner formalizes the Lorentz-scalar exponent and its x-boost covariance.
The future-timelike cone-pairing lemma below gives strict damping on the
interior of the forward cone. This file still does not construct the mass-shell
measure, Bessel overlap integral, or Dirac spinor/Wigner action. Finite-frame
and covariant Dirac results live in separate owners. The forward-tube family
is not a position-space Gaussian; replacing FMD Gaussians by it changes the
variational family.
-/

noncomputable section

namespace InfoGeometry.Physics.RelativisticFMDForwardTube

open InfoGeometry.Physics.LorentzBoostMinkowski

/-- Lower-tube point `z = x - i y`, represented by its real and imaginary parts. -/
local notation "TubePoint" => FourVector × FourVector

/-- Positive-energy mass-shell condition in the (+---) convention. -/
def PositiveMassShell (p : FourVector) (mass : ℝ) : Prop :=
  0 < p.t ∧ minkowskiSq p = mass ^ 2

/-- Damping rate on a positive-energy mass shell. -/
def tubeDamping (p y : FourVector) : ℝ := minkowskiPair p y

/-- The positive-frequency plane-wave exponent `-i p·(x-i y)`.
Its real part is `-p·y`, fixing the convergent lower-tube sign. -/
def forwardTubeExponent (p : FourVector) (z : TubePoint) : ℂ :=
  Complex.ofReal (-minkowskiPair p z.2) +
    Complex.I * (-(minkowskiPair p z.1) : ℂ)

/-- Scalar forward-tube character on one momentum fiber. -/
def forwardTubeCharacter (p : FourVector) (z : TubePoint) : ℂ :=
  Complex.exp (forwardTubeExponent p z)

@[simp] theorem forwardTubeExponent_re (p : FourVector) (z : TubePoint) :
    (forwardTubeExponent p z).re = -minkowskiPair p z.2 := by
  simp [forwardTubeExponent]

/-- Exact modulus of the tube character; damping requires `p·y > 0`. -/
theorem norm_forwardTubeCharacter (p : FourVector) (z : TubePoint) :
    ‖forwardTubeCharacter p z‖ = Real.exp (-minkowskiPair p z.2) := by
  rw [forwardTubeCharacter, Complex.norm_exp, forwardTubeExponent_re]

/-- Strict decay follows once the invariant mass-shell pairing is positive. -/
theorem forwardTubeCharacter_norm_lt_one (p : FourVector) (z : TubePoint)
    (hpair : 0 < minkowskiPair p z.2) :
    ‖forwardTubeCharacter p z‖ < 1 := by
  rw [norm_forwardTubeCharacter]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpair)

/-- The mass shell is invariant under the represented x-boost. -/
theorem boostX_preserves_massShell (φ : ℝ) (p : FourVector) (mass : ℝ)
    (hp : PositiveMassShell p mass) :
    minkowskiSq (boostX φ p) = mass ^ 2 := by
  exact (boostX_preserves_minkowskiSq φ p).trans hp.2

/-- The proper x-boost preserves the future sheet of the mass shell, including
the null case. The invariant quadratic alone does not encode this orientation;
the proof uses the nonnegative light-cone coordinates `t ± x`. -/
theorem boostX_preserves_positiveMassShell (φ : ℝ) (p : FourVector) (mass : ℝ)
    (hp : PositiveMassShell p mass) :
    PositiveMassShell (boostX φ p) mass := by
  refine ⟨?_, boostX_preserves_massShell φ p mass hp⟩
  change 0 < Real.cosh φ * p.t + Real.sinh φ * p.x
  have hpCausal : 0 ≤ minkowskiSq p := by
    rw [hp.2]
    exact sq_nonneg mass
  have htimeSq : 0 ≤ p.t ^ 2 - p.x ^ 2 := by
    dsimp [minkowskiSq, minkowskiPair] at hpCausal
    nlinarith [sq_nonneg p.y, sq_nonneg p.z]
  have hfactor : p.t ^ 2 - p.x ^ 2 =
      (p.t + p.x) * (p.t - p.x) := by ring
  have hplus : 0 ≤ p.t + p.x := by
    by_contra h
    have hneg : p.t + p.x < 0 := lt_of_not_ge h
    have hpos : 0 < p.t - p.x := by linarith [hp.1]
    have hprod : (p.t + p.x) * (p.t - p.x) < 0 :=
      mul_neg_of_neg_of_pos hneg hpos
    rw [hfactor] at htimeSq
    linarith
  have hminus : 0 ≤ p.t - p.x := by
    by_contra h
    have hneg : p.t - p.x < 0 := lt_of_not_ge h
    have hpos : 0 < p.t + p.x := by linarith [hp.1]
    have hprod : (p.t + p.x) * (p.t - p.x) < 0 :=
      mul_neg_of_pos_of_neg hpos hneg
    rw [hfactor] at htimeSq
    linarith
  have hlightcone : 0 < p.t + p.x ∨ 0 < p.t - p.x := by
    by_cases h : 0 < p.t + p.x
    · exact Or.inl h
    · right
      have hle : p.t + p.x ≤ 0 := le_of_not_gt h
      linarith [hp.1]
  have hdecomp :
      Real.cosh φ * p.t + Real.sinh φ * p.x =
        (Real.exp φ * (p.t + p.x) +
          Real.exp (-φ) * (p.t - p.x)) / 2 := by
    rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]
    ring
  have hsum : 0 < Real.exp φ * (p.t + p.x) +
      Real.exp (-φ) * (p.t - p.x) := by
    rcases hlightcone with hplusPos | hminusPos
    · have htermPlus : 0 < Real.exp φ * (p.t + p.x) :=
        mul_pos (Real.exp_pos _) hplusPos
      have htermMinus : 0 ≤ Real.exp (-φ) * (p.t - p.x) :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) hminus
      linarith
    · have htermPlus : 0 ≤ Real.exp φ * (p.t + p.x) :=
        mul_nonneg (le_of_lt (Real.exp_pos _)) hplus
      have htermMinus : 0 < Real.exp (-φ) * (p.t - p.x) :=
        mul_pos (Real.exp_pos _) hminusPos
      linarith
  rw [hdecomp]
  exact div_pos hsum (by norm_num)

/-- The proper x-boost preserves the strict future-timelike cone. A positive
Minkowski norm determines a real mass by its positive square root, so the
mass-shell orientation theorem applies without weakening the time component
to a non-strict bound. -/
theorem boostX_preserves_futureTimelike (φ : ℝ) (y : FourVector)
    (hyTime : 0 < y.t) (hyNorm : 0 < minkowskiSq y) :
    0 < (boostX φ y).t ∧ 0 < minkowskiSq (boostX φ y) := by
  let mass : ℝ := Real.sqrt (minkowskiSq y)
  have hmass : 0 < mass := by
    dsimp [mass]
    exact Real.sqrt_pos.2 hyNorm
  have hp : PositiveMassShell y mass := by
    refine ⟨hyTime, ?_⟩
    dsimp [mass]
    exact (Real.sq_sqrt (le_of_lt hyNorm)).symm
  have hboost := boostX_preserves_positiveMassShell φ y mass hp
  exact ⟨hboost.1, by rw [hboost.2]; exact sq_pos_of_pos hmass⟩

/-- Lorentz boosts preserve the tube imaginary norm. -/
theorem boostX_preserves_tubeDirectionNorm (φ : ℝ) (y : FourVector) :
    minkowskiSq (boostX φ y) = minkowskiSq y :=
  boostX_preserves_minkowskiSq φ y

/-- The complex forward-tube exponent is invariant under simultaneous boosts
of momentum and both real spacetime components. -/
theorem forwardTubeExponent_boostX (φ : ℝ) (p : FourVector) (z : TubePoint) :
    forwardTubeExponent (boostX φ p)
      (boostX φ z.1, boostX φ z.2) =
      forwardTubeExponent p z := by
  unfold forwardTubeExponent
  simp only [boostX_preserves_minkowskiPair]

/-- The one-fiber character has exact Lorentz covariance. -/
theorem forwardTubeCharacter_boostX (φ : ℝ) (p : FourVector) (z : TubePoint) :
    forwardTubeCharacter (boostX φ p)
      (boostX φ z.1, boostX φ z.2) =
      forwardTubeCharacter p z := by
  unfold forwardTubeCharacter
  rw [forwardTubeExponent_boostX]

/-- A nonzero future-causal vector paired with a strict future-timelike
vector has positive Minkowski pairing in signature `(+---)`. The momentum
may be null, so this covers the massless shell as well as massive shells. -/
theorem futureCausal_pairing_pos (p y : FourVector)
    (hpTime : 0 < p.t) (hpCausal : 0 ≤ minkowskiSq p)
    (hyTime : 0 < y.t) (hyNorm : 0 < minkowskiSq y) :
    0 < minkowskiPair p y := by
  let sp : ℝ := p.x ^ 2 + p.y ^ 2 + p.z ^ 2
  let sy : ℝ := y.x ^ 2 + y.y ^ 2 + y.z ^ 2
  let dp : ℝ := p.x * y.x + p.y * y.y + p.z * y.z
  have hsp : 0 ≤ sp := by dsimp [sp]; positivity
  have hsy : 0 ≤ sy := by dsimp [sy]; positivity
  have hspTime : sp ≤ p.t ^ 2 := by
    dsimp [sp, minkowskiSq, minkowskiPair] at hpCausal
    nlinarith
  have hsyTime : sy < y.t ^ 2 := by
    dsimp [sy, minkowskiSq, minkowskiPair] at hyNorm
    nlinarith
  have hCauchy : dp ^ 2 ≤ sp * sy := by
    dsimp [dp, sp, sy]
    nlinarith [sq_nonneg (p.x * y.y - p.y * y.x),
      sq_nonneg (p.x * y.z - p.z * y.x),
      sq_nonneg (p.y * y.z - p.z * y.y)]
  have hprod : sp * sy < p.t ^ 2 * y.t ^ 2 := by
    calc
      sp * sy ≤ p.t ^ 2 * sy :=
        mul_le_mul_of_nonneg_right hspTime hsy
      _ < p.t ^ 2 * y.t ^ 2 :=
        mul_lt_mul_of_pos_left hsyTime (sq_pos_of_pos hpTime)
  have hdot : dp < p.t * y.t := by
    by_contra hnot
    have hge : p.t * y.t ≤ dp := le_of_not_gt hnot
    have htime : 0 < p.t * y.t := mul_pos hpTime hyTime
    have hsq : (p.t * y.t) ^ 2 ≤ dp ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hge)
        (add_nonneg (le_of_lt (lt_of_lt_of_le htime hge)) (le_of_lt htime))]
    nlinarith
  dsimp [minkowskiPair, dp] at *
  linarith

/-- A future timelike mass-shell momentum paired with a strict future-timelike
tube direction gives strict exponential damping. -/
theorem massShell_futureTube_pairing_pos (p y : FourVector) (mass : ℝ)
    (hp : PositiveMassShell p mass)
    (hyTime : 0 < y.t) (hyNorm : 0 < minkowskiSq y) :
    0 < tubeDamping p y := by
  apply futureCausal_pairing_pos
  · exact hp.1
  · rw [hp.2]
    exact sq_nonneg mass
  · exact hyTime
  · exact hyNorm

/-- A rest momentum and future-timelike tube direction have positive damping. -/
theorem restMomentum_tubeDamping_pos (mass y0 : ℝ) (hm : 0 < mass) (hy : 0 < y0) :
    0 < tubeDamping ⟨mass, 0, 0, 0⟩ ⟨y0, 0, 0, 0⟩ := by
  simp [tubeDamping, minkowskiPair]
  exact mul_pos hm hy

end InfoGeometry.Physics.RelativisticFMDForwardTube
