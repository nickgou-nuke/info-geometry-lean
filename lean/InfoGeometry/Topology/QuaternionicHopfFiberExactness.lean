/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quaternionic Hopf Map: Exact `S¹`-Fibers, Stereographic Formulas, and Surjectivity

This module formalizes Priorities 7–8 of the Grammar–GNS–Cartan–Hopf dossier:

* `hopfQuat q = q * (-k) * star q` maps the unit sphere `S³ ⊂ ℍ` into purely
  imaginary unit quaternions `S² ⊂ ℝ³` (`hopfMap q`).
* **Exact `S¹`-fiber theorem**: for `q₁, q₂ ∈ S³`,
  `hopfMap q₁ = hopfMap q₂ ↔ ∃ θ : ℝ, q₂ = q₁ * circleElem θ`.
* **Continuous Hopf map**: the polynomial map restricts continuously from `S³` to `S²`.
* **Explicit stereographic section formulas**:
  * `secNotNorth v` on `S² \ {(0, 0, 1)}` (`v₂ ≠ 1`)
  * `secNotSouth v` on `S² \ {(0, 0, -1)}` (`v₂ ≠ -1`)
  both landing in `S³`, continuously on their punctured sphere charts, and
  right-inverting `hopfMap` there. A smooth principal-bundle structure is not
  asserted here.
* **Global surjectivity onto `S²`**: every point of `S²` lies in the image of `S³`.
-/

namespace InfoGeometry.Topology.QuaternionicHopfFiberExactness

open unitInterval

local instance instHopfCirclePeriodPositive : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- Pure imaginary quaternion `-k`. -/
def kMinus : Quaternion ℝ := ⟨0, 0, 0, -1⟩

/-- Quaternionic Hopf map `q ↦ q (-k) q*`. -/
def hopfQuat (q : Quaternion ℝ) : Quaternion ℝ := q * kMinus * star q

/-- Spherical coordinates `ℝ³` readout `(imI, imJ, imK)` of `hopfQuat q`. -/
def hopfMap (q : Quaternion ℝ) : Fin 3 → ℝ :=
  ![(hopfQuat q).imI, (hopfQuat q).imJ, (hopfQuat q).imK]

/-- Unit circle subgroup `S¹ = {cos θ + sin θ · k} ⊂ S³`. -/
noncomputable def circleElem (θ : ℝ) : Quaternion ℝ :=
  ⟨Real.cos θ, 0, 0, Real.sin θ⟩

theorem hopfQuat_re_eq_zero (q : Quaternion ℝ) : (hopfQuat q).re = 0 := by
  simp [hopfQuat, kMinus]
  ring

theorem hopfMap_explicit (q : Quaternion ℝ) :
    hopfMap q =
      ![-2 * (q.re * q.imJ + q.imI * q.imK),
        2 * (q.re * q.imI - q.imJ * q.imK),
        q.imI ^ 2 + q.imJ ^ 2 - q.re ^ 2 - q.imK ^ 2] := by
  ext i
  fin_cases i <;>
    simp [hopfMap, hopfQuat, kMinus] <;>
    ring

theorem hopfMap_components (q : Quaternion ℝ) :
    hopfMap q 0 = -2 * (q.re * q.imJ + q.imI * q.imK) ∧
      hopfMap q 1 = 2 * (q.re * q.imI - q.imJ * q.imK) ∧
      hopfMap q 2 = q.imI ^ 2 + q.imJ ^ 2 - q.re ^ 2 - q.imK ^ 2 := by
  rw [hopfMap_explicit]
  exact ⟨rfl, rfl, rfl⟩

/-- `hopfMap` maps the unit 3-sphere `q.normSq = 1` into `S²`. -/
theorem hopfMap_sphere {q : Quaternion ℝ} (hq : q.normSq = 1) :
    hopfMap q 0 ^ 2 + hopfMap q 1 ^ 2 + hopfMap q 2 ^ 2 = 1 := by
  rcases hopfMap_components q with ⟨h0, h1, h2⟩
  rw [Quaternion.normSq_def'] at hq
  rw [h0, h1, h2]
  have hid :
      (-2 * (q.re * q.imJ + q.imI * q.imK)) ^ 2 +
          (2 * (q.re * q.imI - q.imJ * q.imK)) ^ 2 +
          (q.imI ^ 2 + q.imJ ^ 2 - q.re ^ 2 - q.imK ^ 2) ^ 2 =
        (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 := by ring
  rw [hid, hq, one_pow]

/-- The unit quaternion sphere, as a subtype of the real quaternions. -/
abbrev HopfSphere3 := {q : Quaternion ℝ // q.normSq = 1}

/-- The unit sphere in the three coordinate readout used by `hopfMap`. -/
abbrev HopfSphere2 :=
  {v : Fin 3 → ℝ // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1}

/-- The Hopf map restricted to the unit quaternion sphere. -/
def hopfSphereMap (q : HopfSphere3) : HopfSphere2 :=
  ⟨hopfMap q.val, hopfMap_sphere q.property⟩

/-- The unit circle subgroup written as unit quaternions commuting with `kMinus`. -/
abbrev HopfCircle :=
  {u : Quaternion ℝ // u.normSq = 1 ∧ u.imI = 0 ∧ u.imJ = 0}

instance : One HopfCircle where
  one := ⟨1, by simp⟩

instance : Mul HopfCircle where
  mul u v := ⟨u.val * v.val, by
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, u.property.1, v.property.1]
      norm_num
    · simp [u.property.2.1, u.property.2.2, v.property.2.1, v.property.2.2]
    · simp [u.property.2.1, u.property.2.2, v.property.2.1, v.property.2.2]⟩

instance : Inv HopfCircle where
  inv u := ⟨star u.val, by
    refine ⟨?_, ?_, ?_⟩
    · simpa using u.property.1
    · simp [u.property.2.1]
    · simp [u.property.2.2]⟩

instance : Group HopfCircle :=
  Group.ofLeftAxioms
    (fun u v w => Subtype.ext (mul_assoc u.val v.val w.val))
    (fun u => Subtype.ext (one_mul u.val))
    (fun u => Subtype.ext (by
      change star u.val * u.val = (1 : Quaternion ℝ)
      rw [Quaternion.star_mul_self, u.property.1, Quaternion.coe_one]))

/-- Multiplication of Hopf-circle elements is continuous. -/
theorem continuous_hopfCircle_mul :
    Continuous (fun p : HopfCircle × HopfCircle => p.1 * p.2) := by
  have hmul : Continuous (fun p : HopfCircle × HopfCircle => p.1.val * p.2.val) :=
    continuous_mul.comp₂
      (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  exact hmul.subtype_mk fun p => by
    simp [map_mul, p.1.property.1, p.2.property.1,
      p.1.property.2.1, p.1.property.2.2,
      p.2.property.2.1, p.2.property.2.2]

instance : ContinuousMul HopfCircle where
  continuous_mul := continuous_hopfCircle_mul

/-- Inversion of Hopf-circle elements is continuous. -/
theorem continuous_hopfCircle_inv : Continuous (fun u : HopfCircle => u⁻¹) := by
  have hstar : Continuous (fun u : HopfCircle => star u.val) :=
    continuous_star.comp continuous_subtype_val
  exact hstar.subtype_mk fun u => by
    simp [Quaternion.normSq_star, u.property.1, u.property.2.1, u.property.2.2]

instance : ContinuousInv HopfCircle where
  continuous_inv := continuous_hopfCircle_inv

instance : IsTopologicalGroup HopfCircle :=
  {}

/-- The polynomial coordinate formula makes the ambient Hopf map continuous. -/
theorem continuous_hopfMap : Continuous (hopfMap : Quaternion ℝ → Fin 3 → ℝ) := by
  have h0 : Continuous (fun q : Quaternion ℝ =>
      -2 * (q.re * q.imJ + q.imI * q.imK)) :=
    continuous_const.mul
      ((Quaternion.continuous_re.mul Quaternion.continuous_imJ).add
        (Quaternion.continuous_imI.mul Quaternion.continuous_imK))
  have h1 : Continuous (fun q : Quaternion ℝ =>
      2 * (q.re * q.imI - q.imJ * q.imK)) :=
    continuous_const.mul
      ((Quaternion.continuous_re.mul Quaternion.continuous_imI).sub
        (Quaternion.continuous_imJ.mul Quaternion.continuous_imK))
  have h2 : Continuous (fun q : Quaternion ℝ =>
      q.imI ^ 2 + q.imJ ^ 2 - q.re ^ 2 - q.imK ^ 2) := by
    exact
      (((Quaternion.continuous_imI.pow 2).add (Quaternion.continuous_imJ.pow 2)).sub
        (Quaternion.continuous_re.pow 2)).sub (Quaternion.continuous_imK.pow 2)
  have hexpl : hopfMap = fun q =>
      ![-2 * (q.re * q.imJ + q.imI * q.imK),
        2 * (q.re * q.imI - q.imJ * q.imK),
        q.imI ^ 2 + q.imJ ^ 2 - q.re ^ 2 - q.imK ^ 2] :=
    funext hopfMap_explicit
  change Continuous (fun q : Quaternion ℝ => hopfMap q)
  rw [hexpl]
  exact continuous_pi fun i => by
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- The Hopf map between the unit 3-sphere and the coordinate 2-sphere is continuous. -/
theorem continuous_hopfSphereMap : Continuous hopfSphereMap := by
  exact (continuous_hopfMap.comp continuous_subtype_val).subtype_mk fun q =>
    hopfMap_sphere q.property

theorem circleElem_normSq (θ : ℝ) : (circleElem θ).normSq = 1 := by
  rw [Quaternion.normSq_def']
  simp only [circleElem, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.cos_sq_add_sin_sq θ

private theorem mul_star_self_eq_one {q : Quaternion ℝ} (hq : q.normSq = 1) :
    q * star q = 1 := by
  rw [Quaternion.self_mul_star, hq, Quaternion.coe_one]

private theorem star_mul_self_eq_one {q : Quaternion ℝ} (hq : q.normSq = 1) :
    star q * q = 1 := by
  rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]

private theorem circleElem_conj_kMinus {u : Quaternion ℝ} (hu : u.normSq = 1)
    (hi : u.imI = 0) (hj : u.imJ = 0) :
    u * kMinus * star u = kMinus := by
  have hc : u * kMinus = kMinus * u := by
    ext <;> simp [kMinus, hi, hj]
  rw [hc, mul_assoc, mul_star_self_eq_one hu, mul_one]

theorem hopfMap_circle_invariant (q : Quaternion ℝ) (θ : ℝ) :
    hopfMap (q * circleElem θ) = hopfMap q := by
  have hconj : circleElem θ * kMinus * star (circleElem θ) = kMinus :=
    circleElem_conj_kMinus (circleElem_normSq θ) rfl rfl
  have hq : hopfQuat (q * circleElem θ) = hopfQuat q := by
    dsimp [hopfQuat]
    rw [star_mul]
    calc
      q * circleElem θ * kMinus * (star (circleElem θ) * star q)
          = q * (circleElem θ * kMinus * star (circleElem θ)) * star q := by
            simp only [mul_assoc]
      _ = q * kMinus * star q := by rw [hconj]
  simp only [hopfMap, hq]

private theorem exists_angle_of_unit_circle {u : Quaternion ℝ}
    (hu : u.normSq = 1) (hi : u.imI = 0) (hj : u.imJ = 0) :
    ∃ θ : ℝ, u = circleElem θ := by
  rw [Quaternion.normSq_def', hi, hj] at hu
  have hre_sq : u.re ^ 2 + u.imK ^ 2 = 1 := by linarith
  have hre_bounds : -1 ≤ u.re ∧ u.re ≤ 1 := by
    have h1 : u.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg u.imK]
    constructor <;> nlinarith
  have hsin_sq : Real.sin (Real.arccos u.re) = Real.sqrt (1 - u.re ^ 2) :=
    Real.sin_arccos u.re
  have hsqrt : Real.sqrt (1 - u.re ^ 2) = |u.imK| := by
    have h1 : 1 - u.re ^ 2 = u.imK ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  by_cases him : 0 ≤ u.imK
  · refine ⟨Real.arccos u.re, ?_⟩
    ext
    · simp [circleElem, Real.cos_arccos hre_bounds.1 hre_bounds.2]
    · simp [circleElem, hi]
    · simp [circleElem, hj]
    · simp only [circleElem, hsin_sq, hsqrt, abs_of_nonneg him]
  · refine ⟨-Real.arccos u.re, ?_⟩
    have him_le : u.imK ≤ 0 := le_of_not_ge him
    ext
    · simp [circleElem, Real.cos_neg, Real.cos_arccos hre_bounds.1 hre_bounds.2]
    · simp [circleElem, hi]
    · simp [circleElem, hj]
    · simp [circleElem, Real.sin_neg, hsin_sq, hsqrt, abs_of_nonpos him_le]

/-- Every element of `HopfCircle` has the usual cosine-sine parametrization. -/
theorem hopfCircle_exists_angle (u : HopfCircle) :
    ∃ θ : ℝ, u.val = circleElem θ :=
  exists_angle_of_unit_circle u.property.1 u.property.2.1 u.property.2.2

/-- Right multiplication by the circle fiber preserves the unit 3-sphere. -/
def hopfCircleAction (q : HopfSphere3) (u : HopfCircle) : HopfSphere3 :=
  ⟨q.val * u.val,
    by rw [map_mul, q.property, u.property.1, one_mul]⟩

/-- The unit element acts trivially on the unit 3-sphere. -/
theorem hopfCircleAction_one (q : HopfSphere3) :
    hopfCircleAction q 1 = q := by
  apply Subtype.ext
  change q.val * (1 : HopfCircle).val = q.val
  exact mul_one q.val

/-- Successive right actions compose according to circle multiplication. -/
theorem hopfCircleAction_mul (q : HopfSphere3) (u v : HopfCircle) :
    hopfCircleAction (hopfCircleAction q u) v = hopfCircleAction q (u * v) := by
  apply Subtype.ext
  change (q.val * u.val) * v.val = q.val * (u * v).val
  exact mul_assoc q.val u.val v.val

/-- The circle action on the unit 3-sphere is continuous. -/
theorem continuous_hopfCircleAction :
    Continuous (fun p : HopfSphere3 × HopfCircle => hopfCircleAction p.1 p.2) := by
  have hmul : Continuous (fun p : HopfSphere3 × HopfCircle => p.1.val * p.2.val) :=
    continuous_mul.comp₂
      (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
  exact hmul.subtype_mk fun p => by
    rw [map_mul, p.1.property, p.2.property.1, one_mul]

/-- Right multiplication by the circle fiber leaves the Hopf point unchanged. -/
theorem hopfSphereMap_hopfCircleAction (q : HopfSphere3) (u : HopfCircle) :
    hopfSphereMap (hopfCircleAction q u) = hopfSphereMap q := by
  apply Subtype.ext
  change hopfMap (q.val * u.val) = hopfMap q.val
  obtain ⟨θ, hθ⟩ := hopfCircle_exists_angle u
  rw [hθ]
  exact hopfMap_circle_invariant q.val θ

/-- For a fixed unit quaternion, the circle action is injective in its fiber coordinate. -/
theorem hopfCircleAction_injective_right (q : HopfSphere3) {u v : HopfCircle}
    (h : hopfCircleAction q u = hopfCircleAction q v) : u = v := by
  apply Subtype.ext
  have hval := congrArg Subtype.val h
  change q.val * u.val = q.val * v.val at hval
  have hcancel := congrArg (fun x : Quaternion ℝ => star q.val * x) hval
  calc
    u.val = star q.val * (q.val * u.val) := by
      rw [← mul_assoc, star_mul_self_eq_one q.property, one_mul]
    _ = star q.val * (q.val * v.val) := hcancel
    _ = v.val := by
      rw [← mul_assoc, star_mul_self_eq_one q.property, one_mul]

/-- **Exact `S¹`-fiber theorem**: on `S³`, `hopfMap q₁ = hopfMap q₂` iff
`q₂ = q₁ * circleElem θ` for some `θ : ℝ`. -/
theorem hopfMap_eq_iff_exists_circle {q₁ q₂ : Quaternion ℝ}
    (hq₁ : q₁.normSq = 1) (hq₂ : q₂.normSq = 1) :
    hopfMap q₁ = hopfMap q₂ ↔ ∃ θ : ℝ, q₂ = q₁ * circleElem θ := by
  constructor
  · intro heq
    have hq_eq : hopfQuat q₁ = hopfQuat q₂ := by
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      dsimp [hopfMap] at h0 h1 h2
      ext
      · rw [hopfQuat_re_eq_zero, hopfQuat_re_eq_zero]
      · exact h0
      · exact h1
      · exact h2
    set u : Quaternion ℝ := star q₁ * q₂
    have hu_norm : u.normSq = 1 := by
      dsimp [u]
      rw [map_mul, Quaternion.normSq_star, hq₁, hq₂, one_mul]
    have hq₂_eq : q₂ = q₁ * u := by
      dsimp [u]
      rw [← mul_assoc, mul_star_self_eq_one hq₁, one_mul]
    have hconj_u : u * kMinus * star u = kMinus := by
      have hmid := congrArg (fun x => star q₁ * x * q₁) hq_eq
      dsimp only [hopfQuat] at hmid
      have hL : star q₁ * (q₁ * kMinus * star q₁) * q₁ = kMinus := by
        calc
          star q₁ * (q₁ * kMinus * star q₁) * q₁
              = (star q₁ * q₁) * kMinus * (star q₁ * q₁) := by simp only [mul_assoc]
          _ = 1 * kMinus * 1 := by rw [star_mul_self_eq_one hq₁]
          _ = kMinus := by simp
      have hR : star q₁ * (q₂ * kMinus * star q₂) * q₁ = u * kMinus * star u := by
        dsimp [u]
        rw [star_mul, star_star]
        simp only [mul_assoc]
      rw [hL, hR] at hmid
      exact hmid.symm
    have hcomm : u * kMinus = kMinus * u := by
      have h1 := congrArg (fun x => x * u) hconj_u
      rw [mul_assoc (u * kMinus), star_mul_self_eq_one hu_norm, mul_one] at h1
      exact h1
    have hij : u.imI = 0 ∧ u.imJ = 0 := by
      have hi1 := congrArg (fun x : Quaternion ℝ => x.imI) hcomm
      have hj1 := congrArg (fun x : Quaternion ℝ => x.imJ) hcomm
      simp [kMinus] at hi1 hj1
      constructor <;> linarith
    obtain ⟨θ, hθ⟩ := exists_angle_of_unit_circle hu_norm hij.1 hij.2
    rw [hθ] at hq₂_eq
    exact ⟨θ, hq₂_eq⟩
  · rintro ⟨θ, rfl⟩
    exact (hopfMap_circle_invariant q₁ θ).symm

/-! ### Explicit stereographic local sections and global surjectivity onto `S²` -/

/-- Stereographic local section on `S² \ {(0, 0, 1)}`. -/
noncomputable def secNotNorth (v : Fin 3 → ℝ) : Quaternion ℝ :=
  let s := Real.sqrt ((1 - v 2) / 2)
  ⟨s, v 1 / (2 * s), -v 0 / (2 * s), 0⟩

/-- Stereographic local section on `S² \ {(0, 0, -1)}`. -/
noncomputable def secNotSouth (v : Fin 3 → ℝ) : Quaternion ℝ :=
  let r := Real.sqrt ((1 + v 2) / 2)
  ⟨v 1 / (2 * r), r, 0, -v 0 / (2 * r)⟩

theorem secNotNorth_valid {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (hne : v 2 ≠ 1) :
    (secNotNorth v).normSq = 1 ∧ hopfMap (secNotNorth v) = v := by
  have hv2_lt : v 2 < 1 := by
    have hv2_le : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have : v 2 ≤ 1 := by nlinarith
    exact lt_of_le_of_ne this hne
  have hs_arg : 0 < (1 - v 2) / 2 := by linarith
  set s : ℝ := Real.sqrt ((1 - v 2) / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_arg
  have hs_sq : s ^ 2 = (1 - v 2) / 2 := Real.sq_sqrt hs_arg.le
  have hsum_v01 : v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (1 + v 2) := by linarith
  constructor
  · rw [Quaternion.normSq_def']
    dsimp [secNotNorth]
    change s ^ 2 + (v 1 / (2 * s)) ^ 2 + (-v 0 / (2 * s)) ^ 2 + 0 ^ 2 = 1
    have h4s2 : (2 * s) ^ 2 = 2 * (1 - v 2) := by
      calc
        (2 * s) ^ 2 = 4 * s ^ 2 := by ring
        _ = 4 * ((1 - v 2) / 2) := by rw [hs_sq]
        _ = 2 * (1 - v 2) := by ring
    have hfrac : (v 1 / (2 * s)) ^ 2 + (-v 0 / (2 * s)) ^ 2 = (1 + v 2) / 2 := by
      rw [div_pow, div_pow, ← add_div, h4s2]
      have h12 : 1 - v 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hnum : v 1 ^ 2 + (-v 0) ^ 2 = (1 - v 2) * (1 + v 2) := by linarith
      rw [hnum]
      field_simp [h12]
    linarith
  · rw [hopfMap_explicit]
    dsimp [secNotNorth]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    ext i
    fin_cases i
    · change -2 * (s * (-v 0 / (2 * s)) + (v 1 / (2 * s)) * 0) = v 0
      field_simp [hs_ne]; ring
    · change 2 * (s * (v 1 / (2 * s)) - (-v 0 / (2 * s)) * 0) = v 1
      field_simp [hs_ne]; ring
    · change (v 1 / (2 * s)) ^ 2 + (-v 0 / (2 * s)) ^ 2 - s ^ 2 - 0 ^ 2 = v 2
      have h4s2 : (2 * s) ^ 2 = 2 * (1 - v 2) := by
        calc
          (2 * s) ^ 2 = 4 * s ^ 2 := by ring
          _ = 4 * ((1 - v 2) / 2) := by rw [hs_sq]
          _ = 2 * (1 - v 2) := by ring
      rw [div_pow, div_pow, ← add_div, h4s2]
      have h12 : 1 - v 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hnum : v 1 ^ 2 + (-v 0) ^ 2 = (1 - v 2) * (1 + v 2) := by linarith
      rw [hnum, hs_sq]
      field_simp [h12]
      ring

theorem secNotSouth_valid {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (hne : v 2 ≠ -1) :
    (secNotSouth v).normSq = 1 ∧ hopfMap (secNotSouth v) = v := by
  have hv2_gt : -1 < v 2 := by
    have hv2_le : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have : -1 ≤ v 2 := by nlinarith
    exact lt_of_le_of_ne this (Ne.symm hne)
  have hr_arg : 0 < (1 + v 2) / 2 := by linarith
  set r : ℝ := Real.sqrt ((1 + v 2) / 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr_arg
  have hr_sq : r ^ 2 = (1 + v 2) / 2 := Real.sq_sqrt hr_arg.le
  constructor
  · rw [Quaternion.normSq_def']
    dsimp [secNotSouth]
    change (v 1 / (2 * r)) ^ 2 + r ^ 2 + 0 ^ 2 + (-v 0 / (2 * r)) ^ 2 = 1
    have h4r2 : (2 * r) ^ 2 = 2 * (1 + v 2) := by
      calc
        (2 * r) ^ 2 = 4 * r ^ 2 := by ring
        _ = 4 * ((1 + v 2) / 2) := by rw [hr_sq]
        _ = 2 * (1 + v 2) := by ring
    have hfrac : (v 1 / (2 * r)) ^ 2 + (-v 0 / (2 * r)) ^ 2 = (1 - v 2) / 2 := by
      rw [div_pow, div_pow, ← add_div, h4r2]
      have h12 : 1 + v 2 ≠ 0 := by linarith
      have hnum : v 1 ^ 2 + (-v 0) ^ 2 = (1 + v 2) * (1 - v 2) := by linarith
      rw [hnum]
      field_simp [h12]
    linarith
  · rw [hopfMap_explicit]
    dsimp [secNotSouth]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    ext i
    fin_cases i
    · change -2 * ((v 1 / (2 * r)) * 0 + r * (-v 0 / (2 * r))) = v 0
      field_simp [hr_ne]; ring
    · change 2 * ((v 1 / (2 * r)) * r - 0 * (-v 0 / (2 * r))) = v 1
      field_simp [hr_ne]; ring
    · change r ^ 2 + 0 ^ 2 - (v 1 / (2 * r)) ^ 2 - (-v 0 / (2 * r)) ^ 2 = v 2
      have h4r2 : (2 * r) ^ 2 = 2 * (1 + v 2) := by
        calc
          (2 * r) ^ 2 = 4 * r ^ 2 := by ring
          _ = 4 * ((1 + v 2) / 2) := by rw [hr_sq]
          _ = 2 * (1 + v 2) := by ring
      have hfrac : (v 1 / (2 * r)) ^ 2 + (-v 0 / (2 * r)) ^ 2 = (1 - v 2) / 2 := by
        rw [div_pow, div_pow, ← add_div, h4r2]
        have h12 : 1 + v 2 ≠ 0 := by linarith
        have hnum : v 1 ^ 2 + (-v 0) ^ 2 = (1 + v 2) * (1 - v 2) := by linarith
        rw [hnum]
        field_simp [h12]
      linarith

/-- The unit-sphere chart obtained by deleting the north pole. -/
abbrev HopfSphere2NotNorth := {v : HopfSphere2 // v.val 2 ≠ 1}

/-- The unit-sphere chart obtained by deleting the south pole. -/
abbrev HopfSphere2NotSouth := {v : HopfSphere2 // v.val 2 ≠ -1}

/-- The chart omitting the north pole is open in the coordinate 2-sphere. -/
theorem isOpen_hopfSphere2NotNorth :
    IsOpen {v : HopfSphere2 | v.val 2 ≠ 1} := by
  have hcoord : Continuous (fun v : HopfSphere2 => v.val 2) :=
    (continuous_apply 2).comp continuous_subtype_val
  exact isOpen_ne.preimage hcoord

/-- The chart omitting the south pole is open in the coordinate 2-sphere. -/
theorem isOpen_hopfSphere2NotSouth :
    IsOpen {v : HopfSphere2 | v.val 2 ≠ -1} := by
  have hcoord : Continuous (fun v : HopfSphere2 => v.val 2) :=
    (continuous_apply 2).comp continuous_subtype_val
  exact isOpen_ne.preimage hcoord

/-- The two punctured sphere charts cover the entire coordinate 2-sphere. -/
theorem hopfSphere2_puncturedCharts_cover (v : HopfSphere2) :
    v.val 2 ≠ 1 ∨ v.val 2 ≠ -1 := by
  by_cases h : v.val 2 = 1
  · exact Or.inr (by intro hs; rw [h] at hs; norm_num at hs)
  · exact Or.inl h

/-- The north stereographic section, packaged with its unit-norm proof. -/
noncomputable def secNotNorthOnSphere (v : HopfSphere2NotNorth) : HopfSphere3 :=
  ⟨secNotNorth v.val.val, (secNotNorth_valid v.val.property v.property).1⟩

/-- The south stereographic section, packaged with its unit-norm proof. -/
noncomputable def secNotSouthOnSphere (v : HopfSphere2NotSouth) : HopfSphere3 :=
  ⟨secNotSouth v.val.val, (secNotSouth_valid v.val.property v.property).1⟩

private theorem northSectionSqrt_pos (v : HopfSphere2NotNorth) :
    0 < Real.sqrt ((1 - v.val.val 2) / 2) := by
  have hv2_le : v.val.val 2 ≤ 1 := by
    have hv2_sq : (v.val.val 2) ^ 2 ≤ 1 := by
      have h := v.val.property
      nlinarith [sq_nonneg (v.val.val 0), sq_nonneg (v.val.val 1)]
    nlinarith
  have hv2_lt : v.val.val 2 < 1 := lt_of_le_of_ne hv2_le v.property
  exact Real.sqrt_pos.mpr (by linarith)

private theorem southSectionSqrt_pos (v : HopfSphere2NotSouth) :
    0 < Real.sqrt ((1 + v.val.val 2) / 2) := by
  have hv2_ge : -1 ≤ v.val.val 2 := by
    have hv2_sq : (v.val.val 2) ^ 2 ≤ 1 := by
      have h := v.val.property
      nlinarith [sq_nonneg (v.val.val 0), sq_nonneg (v.val.val 1)]
    nlinarith
  have hv2_gt : -1 < v.val.val 2 := lt_of_le_of_ne hv2_ge (Ne.symm v.property)
  exact Real.sqrt_pos.mpr (by linarith)

private theorem continuous_secNotNorth_underlying :
    Continuous (fun v : HopfSphere2NotNorth => secNotNorth v.val.val) := by
  let hv : Continuous (fun v : HopfSphere2NotNorth => v.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc (i : Fin 3) : Continuous (fun v : HopfSphere2NotNorth => v.val.val i) :=
    (continuous_apply i).comp hv
  have hs : Continuous (fun v : HopfSphere2NotNorth =>
      Real.sqrt ((1 - v.val.val 2) / 2)) :=
    Real.continuous_sqrt.comp ((continuous_const.sub (hc 2)).div_const 2)
  have hd : Continuous (fun v : HopfSphere2NotNorth =>
      2 * Real.sqrt ((1 - v.val.val 2) / 2)) := continuous_const.mul hs
  have hd_ne (v : HopfSphere2NotNorth) :
      2 * Real.sqrt ((1 - v.val.val 2) / 2) ≠ 0 :=
    (mul_pos (by norm_num) (northSectionSqrt_pos v)).ne'
  have htuple : Continuous (fun v : HopfSphere2NotNorth =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![Real.sqrt ((1 - v.val.val 2) / 2),
          v.val.val 1 / (2 * Real.sqrt ((1 - v.val.val 2) / 2)),
          -v.val.val 0 / (2 * Real.sqrt ((1 - v.val.val 2) / 2)), 0] i)) := by
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i : Fin 4 => by
      fin_cases i
      · exact hs
      · exact (hc 1).div hd hd_ne
      · exact (continuous_neg.comp (hc 0)).div hd hd_ne
      · exact continuous_const)
  change Continuous (fun v : HopfSphere2NotNorth =>
    Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 (fun i : Fin 4 =>
        ![Real.sqrt ((1 - v.val.val 2) / 2),
          v.val.val 1 / (2 * Real.sqrt ((1 - v.val.val 2) / 2)),
          -v.val.val 0 / (2 * Real.sqrt ((1 - v.val.val 2) / 2)), 0] i)))
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp htuple

/-- The north stereographic section is continuous on the punctured sphere chart. -/
theorem continuous_secNotNorthOnSphere : Continuous secNotNorthOnSphere := by
  exact continuous_secNotNorth_underlying.subtype_mk fun v =>
    (secNotNorth_valid v.val.property v.property).1

private theorem continuous_secNotSouth_underlying :
    Continuous (fun v : HopfSphere2NotSouth => secNotSouth v.val.val) := by
  let hv : Continuous (fun v : HopfSphere2NotSouth => v.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hc (i : Fin 3) : Continuous (fun v : HopfSphere2NotSouth => v.val.val i) :=
    (continuous_apply i).comp hv
  have hr : Continuous (fun v : HopfSphere2NotSouth =>
      Real.sqrt ((1 + v.val.val 2) / 2)) :=
    Real.continuous_sqrt.comp ((continuous_const.add (hc 2)).div_const 2)
  have hd : Continuous (fun v : HopfSphere2NotSouth =>
      2 * Real.sqrt ((1 + v.val.val 2) / 2)) := continuous_const.mul hr
  have hd_ne (v : HopfSphere2NotSouth) :
      2 * Real.sqrt ((1 + v.val.val 2) / 2) ≠ 0 :=
    (mul_pos (by norm_num) (southSectionSqrt_pos v)).ne'
  have htuple : Continuous (fun v : HopfSphere2NotSouth =>
      WithLp.toLp 2 (fun i : Fin 4 =>
        ![v.val.val 1 / (2 * Real.sqrt ((1 + v.val.val 2) / 2)),
          Real.sqrt ((1 + v.val.val 2) / 2), 0,
          -v.val.val 0 / (2 * Real.sqrt ((1 + v.val.val 2) / 2))] i)) := by
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i : Fin 4 => by
      fin_cases i
      · exact (hc 1).div hd hd_ne
      · exact hr
      · exact continuous_const
      · exact (continuous_neg.comp (hc 0)).div hd hd_ne)
  change Continuous (fun v : HopfSphere2NotSouth =>
    Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 (fun i : Fin 4 =>
        ![v.val.val 1 / (2 * Real.sqrt ((1 + v.val.val 2) / 2)),
          Real.sqrt ((1 + v.val.val 2) / 2), 0,
          -v.val.val 0 / (2 * Real.sqrt ((1 + v.val.val 2) / 2))] i)))
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp htuple

/-- The south stereographic section is continuous on the punctured sphere chart. -/
theorem continuous_secNotSouthOnSphere : Continuous secNotSouthOnSphere := by
  exact continuous_secNotSouth_underlying.subtype_mk fun v =>
    (secNotSouth_valid v.val.property v.property).1

/-- The north stereographic section is a right inverse to the restricted Hopf map. -/
theorem hopfSphereMap_secNotNorthOnSphere (v : HopfSphere2NotNorth) :
    hopfSphereMap (secNotNorthOnSphere v) = v := by
  apply Subtype.ext
  exact (secNotNorth_valid v.val.property v.property).2

/-- The south stereographic section is a right inverse to the restricted Hopf map. -/
theorem hopfSphereMap_secNotSouthOnSphere (v : HopfSphere2NotSouth) :
    hopfSphereMap (secNotSouthOnSphere v) = v := by
  apply Subtype.ext
  exact (secNotSouth_valid v.val.property v.property).2

/-- The north-chart base point lying under a given unit quaternion. -/
def northChartBase (q : HopfSphere3) (hne : (hopfSphereMap q).val 2 ≠ 1) :
    HopfSphere2NotNorth :=
  ⟨hopfSphereMap q, hne⟩

/-- Circle coordinate of a point in the north-chart fiber, relative to its section. -/
noncomputable def northFiberCoordinate (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ 1) : HopfCircle := by
  let base := northChartBase q hne
  let secPoint := secNotNorthOnSphere base
  have hbase : hopfMap secPoint.val = hopfMap q.val := by
    have h := hopfSphereMap_secNotNorthOnSphere base
    change hopfMap secPoint.val = hopfMap q.val
    exact congrArg Subtype.val h
  let hexists :=
    (hopfMap_eq_iff_exists_circle secPoint.property q.property).mp hbase
  let θ := Classical.choose hexists
  have hθ : q.val = secPoint.val * circleElem θ := Classical.choose_spec hexists
  have hratio : star secPoint.val * q.val = circleElem θ := by
    rw [hθ]
    calc
      star secPoint.val * (secPoint.val * circleElem θ) =
          (star secPoint.val * secPoint.val) * circleElem θ := by
            simp only [mul_assoc]
      _ = circleElem θ := by
        rw [star_mul_self_eq_one secPoint.property, one_mul]
  refine ⟨star secPoint.val * q.val, ?_, ?_, ?_⟩
  · calc
      (star secPoint.val * q.val).normSq = (circleElem θ).normSq :=
        congrArg Quaternion.normSq hratio
      _ = 1 := circleElem_normSq θ
  · rw [hratio]
    rfl
  · rw [hratio]
    rfl

@[simp]
theorem northFiberCoordinate_val (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ 1) :
    (northFiberCoordinate q hne).val =
      star (secNotNorthOnSphere (northChartBase q hne)).val * q.val := by
  rfl

/-- The part of `S³` lying over the north-punctured sphere chart. -/
abbrev HopfSphere3OverNorth :=
  {q : HopfSphere3 // (hopfSphereMap q).val 2 ≠ 1}

/-- The circle action restricts to the preimage of the north-punctured chart. -/
def hopfCircleActionOverNorth (q : HopfSphere3OverNorth) (u : HopfCircle) :
    HopfSphere3OverNorth :=
  ⟨hopfCircleAction q.val u, by
    change (hopfSphereMap (hopfCircleAction q.val u)).val 2 ≠ 1
    rw [hopfSphereMap_hopfCircleAction]
    exact q.property⟩

/-- North-chart coordinates: the Hopf base point and the relative circle element. -/
noncomputable def northLocalCoordinates (q : HopfSphere3OverNorth) :
    HopfSphere2NotNorth × HopfCircle :=
  (northChartBase q.val q.property, northFiberCoordinate q.val q.property)

/-- The north-chart product coordinates depend continuously on the sphere point. -/
theorem continuous_northLocalCoordinates : Continuous northLocalCoordinates := by
  have hbaseRaw : Continuous (fun q : HopfSphere3OverNorth => hopfSphereMap q.val) :=
    continuous_hopfSphereMap.comp continuous_subtype_val
  have hbase : Continuous (fun q : HopfSphere3OverNorth =>
      northChartBase q.val q.property) :=
    hbaseRaw.subtype_mk fun q => q.property
  have hq : Continuous (fun q : HopfSphere3OverNorth => q.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hsection : Continuous (fun q : HopfSphere3OverNorth =>
      (secNotNorthOnSphere (northChartBase q.val q.property)).val) :=
    continuous_subtype_val.comp (continuous_secNotNorthOnSphere.comp hbase)
  have hratio : Continuous (fun q : HopfSphere3OverNorth =>
      star (secNotNorthOnSphere (northChartBase q.val q.property)).val * q.val.val) :=
    continuous_mul.comp₂ (continuous_star.comp hsection) hq
  have hcircle : Continuous (fun q : HopfSphere3OverNorth =>
      northFiberCoordinate q.val q.property) := by
    exact hratio.subtype_mk fun q => by
      rw [← northFiberCoordinate_val q.val q.property]
      exact (northFiberCoordinate q.val q.property).property
  exact hbase.prodMk hcircle

/-- North-chart coordinates intertwine the sphere action with right translation on `HopfCircle`. -/
theorem northLocalCoordinates_action (q : HopfSphere3OverNorth) (u : HopfCircle) :
    northLocalCoordinates (hopfCircleActionOverNorth q u) =
      (northChartBase q.val q.property, northFiberCoordinate q.val q.property * u) := by
  apply Prod.ext
  · apply Subtype.ext
    change hopfSphereMap (hopfCircleAction q.val u) = hopfSphereMap q.val
    exact hopfSphereMap_hopfCircleAction q.val u
  · apply Subtype.ext
    have hbase : northChartBase (hopfCircleActionOverNorth q u).val
        (hopfCircleActionOverNorth q u).property = northChartBase q.val q.property := by
      apply Subtype.ext
      change hopfSphereMap (hopfCircleAction q.val u) = hopfSphereMap q.val
      exact hopfSphereMap_hopfCircleAction q.val u
    change (northFiberCoordinate (hopfCircleActionOverNorth q u).val
      (hopfCircleActionOverNorth q u).property).val =
        (northFiberCoordinate q.val q.property * u).val
    rw [northFiberCoordinate_val, hbase]
    change star (secNotNorthOnSphere (northChartBase q.val q.property)).val *
        (q.val * u.val) =
      (northFiberCoordinate q.val q.property).val * u.val
    rw [northFiberCoordinate_val]
    rw [← mul_assoc]

/-- Reconstruct a unit quaternion from a north-chart point and a circle element. -/
noncomputable def northLocalReconstructionValue
    (p : HopfSphere2NotNorth × HopfCircle) : HopfSphere3 :=
  hopfCircleAction (secNotNorthOnSphere p.1) p.2

theorem northLocalReconstructionValue_base (p : HopfSphere2NotNorth × HopfCircle) :
    hopfSphereMap (northLocalReconstructionValue p) = hopfSphereMap (secNotNorthOnSphere p.1) :=
  hopfSphereMap_hopfCircleAction (secNotNorthOnSphere p.1) p.2

/-- Reconstruct a point in the north-chart preimage from product coordinates. -/
noncomputable def northLocalReconstruction
    (p : HopfSphere2NotNorth × HopfCircle) : HopfSphere3OverNorth :=
  ⟨northLocalReconstructionValue p, by
    change (hopfSphereMap (northLocalReconstructionValue p)).val 2 ≠ 1
    rw [northLocalReconstructionValue_base, hopfSphereMap_secNotNorthOnSphere]
    exact p.1.property⟩

/-- Reconstruction from the north-chart product is continuous. -/
theorem continuous_northLocalReconstruction :
    Continuous northLocalReconstruction := by
  have hpair : Continuous (fun p : HopfSphere2NotNorth × HopfCircle =>
      (secNotNorthOnSphere p.1, p.2)) :=
    (continuous_secNotNorthOnSphere.comp continuous_fst).prodMk continuous_snd
  have hraw : Continuous (fun p : HopfSphere2NotNorth × HopfCircle =>
      hopfCircleAction (secNotNorthOnSphere p.1) p.2) :=
    continuous_hopfCircleAction.comp hpair
  exact hraw.subtype_mk fun p => by
    change (hopfSphereMap (northLocalReconstructionValue p)).val 2 ≠ 1
    rw [northLocalReconstructionValue_base, hopfSphereMap_secNotNorthOnSphere]
    exact p.1.property

/-- The north section and its circle coordinate reconstruct the original point. -/
theorem northFiberCoordinate_reconstruct (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ 1) :
    hopfCircleAction (secNotNorthOnSphere (northChartBase q hne))
      (northFiberCoordinate q hne) = q := by
  apply Subtype.ext
  dsimp only [hopfCircleAction, northFiberCoordinate]
  calc
    (secNotNorthOnSphere (northChartBase q hne)).val *
        (star (secNotNorthOnSphere (northChartBase q hne)).val * q.val) =
        ((secNotNorthOnSphere (northChartBase q hne)).val *
          star (secNotNorthOnSphere (northChartBase q hne)).val) * q.val := by
            simp only [mul_assoc]
    _ = q.val := by
      rw [mul_star_self_eq_one (secNotNorthOnSphere (northChartBase q hne)).property]
      simp

/-- The coordinate reconstruction is a left inverse on the north-chart preimage. -/
theorem northLocalReconstruction_left_inv (q : HopfSphere3OverNorth) :
    northLocalReconstruction (northLocalCoordinates q) = q := by
  apply Subtype.ext
  dsimp only [northLocalReconstruction, northLocalCoordinates]
  dsimp only [northLocalReconstructionValue]
  apply Subtype.ext
  change (hopfCircleAction
    (secNotNorthOnSphere (northChartBase q.val q.property))
    (northFiberCoordinate q.val q.property)).val = q.val
  exact congrArg Subtype.val (northFiberCoordinate_reconstruct q.val q.property)

/-- Taking north-chart coordinates after reconstruction returns the product point. -/
theorem northLocalCoordinates_right_inv
    (p : HopfSphere2NotNorth × HopfCircle) :
    northLocalCoordinates (northLocalReconstruction p) = p := by
  dsimp only [northLocalCoordinates, northLocalReconstruction]
  apply Prod.ext
  · apply Subtype.ext
    change hopfSphereMap (northLocalReconstructionValue p) = p.1.val
    rw [northLocalReconstructionValue_base, hopfSphereMap_secNotNorthOnSphere]
  · apply Subtype.ext
    have hbase : northChartBase (northLocalReconstruction p).val
        (northLocalReconstruction p).property = p.1 := by
      apply Subtype.ext
      change hopfSphereMap (northLocalReconstructionValue p) = p.1.val
      rw [northLocalReconstructionValue_base, hopfSphereMap_secNotNorthOnSphere]
    change (northFiberCoordinate (northLocalReconstruction p).val
      (northLocalReconstruction p).property).val = p.2.val
    rw [northFiberCoordinate_val, hbase]
    change star (secNotNorthOnSphere p.1).val *
      (hopfCircleAction (secNotNorthOnSphere p.1) p.2).val = p.2.val
    change star (secNotNorthOnSphere p.1).val *
      ((secNotNorthOnSphere p.1).val * p.2.val) = p.2.val
    calc
      star (secNotNorthOnSphere p.1).val *
          ((secNotNorthOnSphere p.1).val * p.2.val) =
          (star (secNotNorthOnSphere p.1).val *
            (secNotNorthOnSphere p.1).val) * p.2.val := by
              simp only [mul_assoc]
      _ = p.2.val := by
        rw [star_mul_self_eq_one (secNotNorthOnSphere p.1).property, one_mul]

/-- The Hopf map is a product over the chart omitting the north pole. -/
noncomputable def hopfNorthChartHomeomorph :
    HopfSphere3OverNorth ≃ₜ HopfSphere2NotNorth × HopfCircle :=
  { toEquiv :=
      { toFun := northLocalCoordinates
        invFun := northLocalReconstruction
        left_inv := northLocalReconstruction_left_inv
        right_inv := northLocalCoordinates_right_inv }
    continuous_toFun := continuous_northLocalCoordinates
    continuous_invFun := continuous_northLocalReconstruction }

/-- Every point over the north chart is the section value times one circle element. -/
theorem northChart_fiber_decomposition (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ 1) :
    ∃ u : HopfCircle,
      hopfCircleAction (secNotNorthOnSphere (northChartBase q hne)) u = q :=
  ⟨northFiberCoordinate q hne, northFiberCoordinate_reconstruct q hne⟩

/-- The north-chart circle coordinate is unique. -/
theorem northChart_fiber_decomposition_unique (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ 1) :
    ∃! u : HopfCircle,
      hopfCircleAction (secNotNorthOnSphere (northChartBase q hne)) u = q := by
  refine ⟨northFiberCoordinate q hne, northFiberCoordinate_reconstruct q hne, ?_⟩
  intro u hu
  apply hopfCircleAction_injective_right _
    (hu.trans (northFiberCoordinate_reconstruct q hne).symm)

/-- The south-chart base point lying under a given unit quaternion. -/
def southChartBase (q : HopfSphere3) (hne : (hopfSphereMap q).val 2 ≠ -1) :
    HopfSphere2NotSouth :=
  ⟨hopfSphereMap q, hne⟩

/-- Circle coordinate of a point in the south-chart fiber, relative to its section. -/
noncomputable def southFiberCoordinate (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ -1) : HopfCircle := by
  let base := southChartBase q hne
  let secPoint := secNotSouthOnSphere base
  have hbase : hopfMap secPoint.val = hopfMap q.val := by
    have h := hopfSphereMap_secNotSouthOnSphere base
    change hopfMap secPoint.val = hopfMap q.val
    exact congrArg Subtype.val h
  let hexists :=
    (hopfMap_eq_iff_exists_circle secPoint.property q.property).mp hbase
  let θ := Classical.choose hexists
  have hθ : q.val = secPoint.val * circleElem θ := Classical.choose_spec hexists
  have hratio : star secPoint.val * q.val = circleElem θ := by
    rw [hθ]
    calc
      star secPoint.val * (secPoint.val * circleElem θ) =
          (star secPoint.val * secPoint.val) * circleElem θ := by
            simp only [mul_assoc]
      _ = circleElem θ := by
        rw [star_mul_self_eq_one secPoint.property, one_mul]
  refine ⟨star secPoint.val * q.val, ?_, ?_, ?_⟩
  · calc
      (star secPoint.val * q.val).normSq = (circleElem θ).normSq :=
        congrArg Quaternion.normSq hratio
      _ = 1 := circleElem_normSq θ
  · rw [hratio]
    rfl
  · rw [hratio]
    rfl

@[simp]
theorem southFiberCoordinate_val (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ -1) :
    (southFiberCoordinate q hne).val =
      star (secNotSouthOnSphere (southChartBase q hne)).val * q.val := by
  rfl

/-- The part of `S³` lying over the south-punctured sphere chart. -/
abbrev HopfSphere3OverSouth :=
  {q : HopfSphere3 // (hopfSphereMap q).val 2 ≠ -1}

/-- The circle action restricts to the preimage of the south-punctured chart. -/
def hopfCircleActionOverSouth (q : HopfSphere3OverSouth) (u : HopfCircle) :
    HopfSphere3OverSouth :=
  ⟨hopfCircleAction q.val u, by
    change (hopfSphereMap (hopfCircleAction q.val u)).val 2 ≠ -1
    rw [hopfSphereMap_hopfCircleAction]
    exact q.property⟩

/-- South-chart coordinates: the Hopf base point and the relative circle element. -/
noncomputable def southLocalCoordinates (q : HopfSphere3OverSouth) :
    HopfSphere2NotSouth × HopfCircle :=
  (southChartBase q.val q.property, southFiberCoordinate q.val q.property)

/-- The south-chart product coordinates depend continuously on the sphere point. -/
theorem continuous_southLocalCoordinates : Continuous southLocalCoordinates := by
  have hbaseRaw : Continuous (fun q : HopfSphere3OverSouth => hopfSphereMap q.val) :=
    continuous_hopfSphereMap.comp continuous_subtype_val
  have hbase : Continuous (fun q : HopfSphere3OverSouth =>
      southChartBase q.val q.property) :=
    hbaseRaw.subtype_mk fun q => q.property
  have hq : Continuous (fun q : HopfSphere3OverSouth => q.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hsection : Continuous (fun q : HopfSphere3OverSouth =>
      (secNotSouthOnSphere (southChartBase q.val q.property)).val) :=
    continuous_subtype_val.comp (continuous_secNotSouthOnSphere.comp hbase)
  have hratio : Continuous (fun q : HopfSphere3OverSouth =>
      star (secNotSouthOnSphere (southChartBase q.val q.property)).val * q.val.val) :=
    continuous_mul.comp₂ (continuous_star.comp hsection) hq
  have hcircle : Continuous (fun q : HopfSphere3OverSouth =>
      southFiberCoordinate q.val q.property) := by
    exact hratio.subtype_mk fun q => by
      rw [← southFiberCoordinate_val q.val q.property]
      exact (southFiberCoordinate q.val q.property).property
  exact hbase.prodMk hcircle

/-- South-chart coordinates intertwine the sphere action with right translation on `HopfCircle`. -/
theorem southLocalCoordinates_action (q : HopfSphere3OverSouth) (u : HopfCircle) :
    southLocalCoordinates (hopfCircleActionOverSouth q u) =
      (southChartBase q.val q.property, southFiberCoordinate q.val q.property * u) := by
  apply Prod.ext
  · apply Subtype.ext
    change hopfSphereMap (hopfCircleAction q.val u) = hopfSphereMap q.val
    exact hopfSphereMap_hopfCircleAction q.val u
  · apply Subtype.ext
    have hbase : southChartBase (hopfCircleActionOverSouth q u).val
        (hopfCircleActionOverSouth q u).property = southChartBase q.val q.property := by
      apply Subtype.ext
      change hopfSphereMap (hopfCircleAction q.val u) = hopfSphereMap q.val
      exact hopfSphereMap_hopfCircleAction q.val u
    change (southFiberCoordinate (hopfCircleActionOverSouth q u).val
      (hopfCircleActionOverSouth q u).property).val =
        (southFiberCoordinate q.val q.property * u).val
    rw [southFiberCoordinate_val, hbase]
    change star (secNotSouthOnSphere (southChartBase q.val q.property)).val *
        (q.val * u.val) =
      (southFiberCoordinate q.val q.property).val * u.val
    rw [southFiberCoordinate_val]
    rw [← mul_assoc]

/-- The south section and its circle coordinate reconstruct the original point. -/
theorem southFiberCoordinate_reconstruct (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ -1) :
    hopfCircleAction (secNotSouthOnSphere (southChartBase q hne))
      (southFiberCoordinate q hne) = q := by
  apply Subtype.ext
  dsimp only [hopfCircleAction, southFiberCoordinate]
  calc
    (secNotSouthOnSphere (southChartBase q hne)).val *
        (star (secNotSouthOnSphere (southChartBase q hne)).val * q.val) =
        ((secNotSouthOnSphere (southChartBase q hne)).val *
          star (secNotSouthOnSphere (southChartBase q hne)).val) * q.val := by
            simp only [mul_assoc]
    _ = q.val := by
      rw [mul_star_self_eq_one (secNotSouthOnSphere (southChartBase q hne)).property]
      simp

/-- Reconstruct a unit quaternion from a south-chart point and a circle element. -/
noncomputable def southLocalReconstructionValue
    (p : HopfSphere2NotSouth × HopfCircle) : HopfSphere3 :=
  hopfCircleAction (secNotSouthOnSphere p.1) p.2

theorem southLocalReconstructionValue_base (p : HopfSphere2NotSouth × HopfCircle) :
    hopfSphereMap (southLocalReconstructionValue p) = hopfSphereMap (secNotSouthOnSphere p.1) :=
  hopfSphereMap_hopfCircleAction (secNotSouthOnSphere p.1) p.2

/-- Reconstruct a point in the south-chart preimage from product coordinates. -/
noncomputable def southLocalReconstruction
    (p : HopfSphere2NotSouth × HopfCircle) : HopfSphere3OverSouth :=
  ⟨southLocalReconstructionValue p, by
    change (hopfSphereMap (southLocalReconstructionValue p)).val 2 ≠ -1
    rw [southLocalReconstructionValue_base, hopfSphereMap_secNotSouthOnSphere]
    exact p.1.property⟩

/-- Reconstruction from the south-chart product is continuous. -/
theorem continuous_southLocalReconstruction :
    Continuous southLocalReconstruction := by
  have hpair : Continuous (fun p : HopfSphere2NotSouth × HopfCircle =>
      (secNotSouthOnSphere p.1, p.2)) :=
    (continuous_secNotSouthOnSphere.comp continuous_fst).prodMk continuous_snd
  have hraw : Continuous (fun p : HopfSphere2NotSouth × HopfCircle =>
      hopfCircleAction (secNotSouthOnSphere p.1) p.2) :=
    continuous_hopfCircleAction.comp hpair
  exact hraw.subtype_mk fun p => by
    change (hopfSphereMap (southLocalReconstructionValue p)).val 2 ≠ -1
    rw [southLocalReconstructionValue_base, hopfSphereMap_secNotSouthOnSphere]
    exact p.1.property

/-- The south-chart coordinate reconstruction is a left inverse. -/
theorem southLocalReconstruction_left_inv (q : HopfSphere3OverSouth) :
    southLocalReconstruction (southLocalCoordinates q) = q := by
  apply Subtype.ext
  dsimp only [southLocalReconstruction, southLocalCoordinates]
  dsimp only [southLocalReconstructionValue]
  apply Subtype.ext
  change (hopfCircleAction
    (secNotSouthOnSphere (southChartBase q.val q.property))
    (southFiberCoordinate q.val q.property)).val = q.val
  exact congrArg Subtype.val (southFiberCoordinate_reconstruct q.val q.property)

/-- Taking south-chart coordinates after reconstruction returns the product point. -/
theorem southLocalCoordinates_right_inv
    (p : HopfSphere2NotSouth × HopfCircle) :
    southLocalCoordinates (southLocalReconstruction p) = p := by
  dsimp only [southLocalCoordinates, southLocalReconstruction]
  apply Prod.ext
  · apply Subtype.ext
    change hopfSphereMap (southLocalReconstructionValue p) = p.1.val
    rw [southLocalReconstructionValue_base, hopfSphereMap_secNotSouthOnSphere]
  · apply Subtype.ext
    have hbase : southChartBase (southLocalReconstruction p).val
        (southLocalReconstruction p).property = p.1 := by
      apply Subtype.ext
      change hopfSphereMap (southLocalReconstructionValue p) = p.1.val
      rw [southLocalReconstructionValue_base, hopfSphereMap_secNotSouthOnSphere]
    change (southFiberCoordinate (southLocalReconstruction p).val
      (southLocalReconstruction p).property).val = p.2.val
    rw [southFiberCoordinate_val, hbase]
    change star (secNotSouthOnSphere p.1).val *
      (hopfCircleAction (secNotSouthOnSphere p.1) p.2).val = p.2.val
    change star (secNotSouthOnSphere p.1).val *
      ((secNotSouthOnSphere p.1).val * p.2.val) = p.2.val
    calc
      star (secNotSouthOnSphere p.1).val *
          ((secNotSouthOnSphere p.1).val * p.2.val) =
          (star (secNotSouthOnSphere p.1).val *
            (secNotSouthOnSphere p.1).val) * p.2.val := by
              simp only [mul_assoc]
      _ = p.2.val := by
        rw [star_mul_self_eq_one (secNotSouthOnSphere p.1).property, one_mul]

/-- The Hopf map is a product over the chart omitting the south pole. -/
noncomputable def hopfSouthChartHomeomorph :
    HopfSphere3OverSouth ≃ₜ HopfSphere2NotSouth × HopfCircle :=
  { toEquiv :=
      { toFun := southLocalCoordinates
        invFun := southLocalReconstruction
        left_inv := southLocalReconstruction_left_inv
        right_inv := southLocalCoordinates_right_inv }
    continuous_toFun := continuous_southLocalCoordinates
    continuous_invFun := continuous_southLocalReconstruction }

/-- The overlap of the two punctured charts. -/
abbrev HopfSphere2Overlap :=
  {v : HopfSphere2 // v.val 2 ≠ 1 ∧ v.val 2 ≠ -1}

/-- The equatorial circle in the coordinate 2-sphere. -/
abbrev HopfSphere2Equator := {v : HopfSphere2 // v.val 2 = 0}

/-- The equator lies in the overlap of the two stereographic charts. -/
def equatorToHopfOverlap (v : HopfSphere2Equator) : HopfSphere2Overlap :=
  ⟨v.val, by
    constructor
    · intro h
      rw [v.property] at h
      norm_num at h
    · intro h
      rw [v.property] at h
      norm_num at h⟩

private theorem relativeEquatorSections_formula {a x y : ℝ}
    (ha : a ^ 2 = 1 / 2) (hxy : x ^ 2 + y ^ 2 = 1) :
    star (⟨a, y / (2 * a), -x / (2 * a), 0⟩ : Quaternion ℝ) *
        ⟨y / (2 * a), a, 0, -x / (2 * a)⟩ =
      ⟨y, 0, 0, -x⟩ := by
  have ha0 : a ≠ 0 := by
    intro hzero
    rw [hzero] at ha
    norm_num at ha
  have h2a : 2 * a ^ 2 = 1 := by linear_combination (2 : ℝ) * ha
  have hy : y / (2 * a) = a * y := by
    field_simp [ha0]
    calc
      y = y * 1 := by ring
      _ = y * (2 * a ^ 2) := by rw [h2a]
      _ = y * 2 * a ^ 2 := by ring
  have hx : -x / (2 * a) = -(a * x) := by
    field_simp [ha0]
    linear_combination x * h2a
  ext
  · simp only [Quaternion.re_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    rw [hy]
    simp only [zero_mul, mul_zero, sub_zero, neg_zero, neg_mul]
    calc
      a * (a * y) - -(a * y * a) = (2 * a ^ 2) * y := by ring
      _ = y := by rw [h2a]; ring
  · simp only [Quaternion.imI_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    rw [hy, hx]
    simp only [mul_zero, sub_zero, neg_zero, neg_mul, neg_neg]
    calc
      a * a + -(a * y * (a * y)) + (a * x * -(a * x)) =
          a ^ 2 * (1 - (x ^ 2 + y ^ 2)) := by ring
      _ = 0 := by rw [hxy]; ring
  · simp only [Quaternion.imJ_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    rw [hy, hx]
    ring
  · simp only [Quaternion.imK_mul, Quaternion.re_star,
      Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    rw [hx]
    simp only [zero_mul, mul_zero, add_zero, neg_zero, neg_neg]
    calc
      a * -(a * x) - a * x * a = -(2 * a ^ 2) * x := by ring
      _ = -x := by rw [h2a]; ring

/-- The point of the north chart underlying an overlap point. -/
def overlapNorthBase (v : HopfSphere2Overlap) : HopfSphere2NotNorth :=
  ⟨v.val, v.property.1⟩

/-- The point of the south chart underlying an overlap point. -/
def overlapSouthBase (v : HopfSphere2Overlap) : HopfSphere2NotSouth :=
  ⟨v.val, v.property.2⟩

/-- The south section, viewed as a point over the north chart on the overlap. -/
noncomputable def southSectionOverNorth (v : HopfSphere2Overlap) :
    HopfSphere3OverNorth :=
  ⟨secNotSouthOnSphere (overlapSouthBase v), by
    change (hopfSphereMap (secNotSouthOnSphere (overlapSouthBase v))).val 2 ≠ 1
    rw [hopfSphereMap_secNotSouthOnSphere]
    exact v.property.1⟩

/-- The south section varies continuously as a point over the north chart. -/
theorem continuous_southSectionOverNorth :
    Continuous southSectionOverNorth := by
  have hbase : Continuous overlapSouthBase :=
    continuous_subtype_val.subtype_mk fun v => v.property.2
  have hsection : Continuous (fun v : HopfSphere2Overlap =>
      secNotSouthOnSphere (overlapSouthBase v)) :=
    continuous_secNotSouthOnSphere.comp hbase
  exact hsection.subtype_mk fun v => by
    change (hopfSphereMap (secNotSouthOnSphere (overlapSouthBase v))).val 2 ≠ 1
    rw [hopfSphereMap_secNotSouthOnSphere]
    exact v.property.1

/-- The north section, viewed as a point over the south chart on the overlap. -/
noncomputable def northSectionOverSouth (v : HopfSphere2Overlap) :
    HopfSphere3OverSouth :=
  ⟨secNotNorthOnSphere (overlapNorthBase v), by
    change (hopfSphereMap (secNotNorthOnSphere (overlapNorthBase v))).val 2 ≠ -1
    rw [hopfSphereMap_secNotNorthOnSphere]
    exact v.property.2⟩

/-- The north section varies continuously as a point over the south chart. -/
theorem continuous_northSectionOverSouth :
    Continuous northSectionOverSouth := by
  have hbase : Continuous overlapNorthBase :=
    continuous_subtype_val.subtype_mk fun v => v.property.1
  have hsection : Continuous (fun v : HopfSphere2Overlap =>
      secNotNorthOnSphere (overlapNorthBase v)) :=
    continuous_secNotNorthOnSphere.comp hbase
  exact hsection.subtype_mk fun v => by
    change (hopfSphereMap (secNotNorthOnSphere (overlapNorthBase v))).val 2 ≠ -1
    rw [hopfSphereMap_secNotNorthOnSphere]
    exact v.property.2

/-- Transition from south-section coordinates to north-section coordinates. -/
noncomputable def hopfTransitionNorthSouth (v : HopfSphere2Overlap) : HopfCircle :=
  northFiberCoordinate (secNotSouthOnSphere (overlapSouthBase v)) (by
    rw [hopfSphereMap_secNotSouthOnSphere]
    exact v.property.1)

/-- The transition element is the relative quaternion of the two sections. -/
theorem hopfTransitionNorthSouth_val (v : HopfSphere2Overlap) :
    (hopfTransitionNorthSouth v).val =
      star (secNotNorthOnSphere (overlapNorthBase v)).val *
        (secNotSouthOnSphere (overlapSouthBase v)).val := by
  dsimp only [hopfTransitionNorthSouth]
  rw [northFiberCoordinate_val]
  have hbase :
      northChartBase (secNotSouthOnSphere (overlapSouthBase v))
        (by rw [hopfSphereMap_secNotSouthOnSphere]; exact v.property.1) =
      overlapNorthBase v := by
    apply Subtype.ext
    exact hopfSphereMap_secNotSouthOnSphere (overlapSouthBase v)
  rw [hbase]

/-- On the equator, the north-to-south clutching map sends `(x,y)` to the
circle quaternion `y - x k`. -/
theorem hopfTransitionNorthSouth_equator (v : HopfSphere2Equator) :
    (hopfTransitionNorthSouth (equatorToHopfOverlap v)).val =
      ⟨v.val.val 1, 0, 0, -v.val.val 0⟩ := by
  let a : ℝ := Real.sqrt (1 / 2)
  let x : ℝ := v.val.val 0
  let y : ℝ := v.val.val 1
  have ha : a ^ 2 = 1 / 2 := by
    dsimp [a]
    exact Real.sq_sqrt (by norm_num)
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    dsimp [x, y]
    simpa [v.property] using v.val.property
  have hnorth :
      (secNotNorthOnSphere (overlapNorthBase (equatorToHopfOverlap v))).val =
        (⟨a, y / (2 * a), -x / (2 * a), 0⟩ : Quaternion ℝ) := by
    dsimp only [secNotNorthOnSphere, overlapNorthBase, equatorToHopfOverlap]
    simp [secNotNorth, a, x, y, v.property]
  have hsouth :
      (secNotSouthOnSphere (overlapSouthBase (equatorToHopfOverlap v))).val =
        (⟨y / (2 * a), a, 0, -x / (2 * a)⟩ : Quaternion ℝ) := by
    dsimp only [secNotSouthOnSphere, overlapSouthBase, equatorToHopfOverlap]
    simp [secNotSouth, a, x, y, v.property]
  rw [hopfTransitionNorthSouth_val, hnorth, hsouth]
  exact relativeEquatorSections_formula ha hxy

/-- The chart transition is continuous on the overlap. -/
theorem continuous_hopfTransitionNorthSouth :
    Continuous hopfTransitionNorthSouth := by
  exact continuous_snd.comp
    (continuous_northLocalCoordinates.comp continuous_southSectionOverNorth)

/-- The inclusion of the equator into the two-chart overlap is continuous. -/
theorem continuous_equatorToHopfOverlap :
    Continuous equatorToHopfOverlap := by
  exact continuous_subtype_val.subtype_mk fun v =>
    (equatorToHopfOverlap v).property

/-- The equatorial restriction of the north-to-south clutching map. -/
noncomputable def hopfEquatorTransition (v : HopfSphere2Equator) : HopfCircle :=
  hopfTransitionNorthSouth (equatorToHopfOverlap v)

/-- The equatorial clutching map is continuous. -/
theorem continuous_hopfEquatorTransition : Continuous hopfEquatorTransition :=
  continuous_hopfTransitionNorthSouth.comp continuous_equatorToHopfOverlap

/-- Recover the equator point from the real and `k` coordinates of a circle
quaternion. -/
def hopfEquatorPointOfCircle (u : HopfCircle) : HopfSphere2Equator := by
  have hnorm : u.val.re ^ 2 + u.val.imK ^ 2 = 1 := by
    have h := u.property.1
    rw [Quaternion.normSq_def', u.property.2.1, u.property.2.2] at h
    simpa using h
  refine ⟨⟨![-u.val.imK, u.val.re, 0], ?_⟩, rfl⟩
  change (-u.val.imK) ^ 2 + u.val.re ^ 2 + 0 ^ 2 = 1
  calc
    (-u.val.imK) ^ 2 + u.val.re ^ 2 + 0 ^ 2 =
        u.val.re ^ 2 + u.val.imK ^ 2 := by ring
    _ = 1 := hnorm

/-- The inverse-coordinate map on the circle is continuous. -/
theorem continuous_hopfEquatorPointOfCircle :
    Continuous hopfEquatorPointOfCircle := by
  have hraw : Continuous (fun u : HopfCircle =>
      (![-u.val.imK, u.val.re, 0] : Fin 3 → ℝ)) := by
    exact continuous_pi fun i => by
      fin_cases i
      · exact continuous_neg.comp
          (Quaternion.continuous_imK.comp continuous_subtype_val)
      · exact Quaternion.continuous_re.comp continuous_subtype_val
      · exact continuous_const
  have hsphere : Continuous (fun u : HopfCircle =>
      (hopfEquatorPointOfCircle u).val) :=
    hraw.subtype_mk fun u => (hopfEquatorPointOfCircle u).val.property
  exact hsphere.subtype_mk fun u => (hopfEquatorPointOfCircle u).property

/-- Converting to the circle and back fixes an equator point. -/
theorem hopfEquatorPointOfCircle_transition (v : HopfSphere2Equator) :
    hopfEquatorPointOfCircle (hopfEquatorTransition v) = v := by
  apply Subtype.ext
  apply Subtype.ext
  change ![-(hopfEquatorTransition v).val.imK,
    (hopfEquatorTransition v).val.re, 0] = v.val.val
  rw [hopfEquatorTransition, hopfTransitionNorthSouth_equator]
  funext i
  fin_cases i
  · simp
  · simp
  · simpa using v.property.symm

/-- Converting to the equator and back fixes a Hopf-circle element. -/
theorem hopfEquatorTransition_pointOfCircle (u : HopfCircle) :
    hopfEquatorTransition (hopfEquatorPointOfCircle u) = u := by
  apply Subtype.ext
  ext
  · simp [hopfEquatorTransition, hopfTransitionNorthSouth_equator,
      hopfEquatorPointOfCircle]
  · simp [hopfEquatorTransition, hopfTransitionNorthSouth_equator,
      hopfEquatorPointOfCircle, u.property.2.1]
  · simp [hopfEquatorTransition, hopfTransitionNorthSouth_equator,
      hopfEquatorPointOfCircle, u.property.2.2]
  · simp [hopfEquatorTransition, hopfTransitionNorthSouth_equator,
      hopfEquatorPointOfCircle]

/-- The equatorial clutching map is a homeomorphism of circles. -/
noncomputable def hopfEquatorTransitionHomeomorph :
    HopfSphere2Equator ≃ₜ HopfCircle :=
  { toEquiv :=
      { toFun := hopfEquatorTransition
        invFun := hopfEquatorPointOfCircle
        left_inv := hopfEquatorPointOfCircle_transition
        right_inv := hopfEquatorTransition_pointOfCircle }
    continuous_toFun := continuous_hopfEquatorTransition
    continuous_invFun := continuous_hopfEquatorPointOfCircle }

/-- The point of the Hopf circle with angle `θ`, regarded as a unit quaternion. -/
noncomputable def hopfCircleOfAngle (θ : ℝ) : HopfCircle :=
  ⟨circleElem θ, circleElem_normSq θ, by simp [circleElem], by simp [circleElem]⟩

/-- Read the real and `k` coordinates of a Hopf-circle quaternion as a point of
the complex unit circle. -/
noncomputable def hopfCircleComplexCoord (u : HopfCircle) : Circle := by
  let z : ℂ := ⟨u.val.re, u.val.imK⟩
  have hnormSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    have h := u.property.1
    rw [Quaternion.normSq_def', u.property.2.1, u.property.2.2] at h
    simpa [z, pow_two] using h
  have hnorm : ‖z‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hnormSq] at h
    nlinarith [norm_nonneg z]
  exact ⟨z, by simpa [Submonoid.unitSphere] using hnorm⟩

/-- Reconstruct a Hopf-circle quaternion from its complex unit-circle coordinate. -/
def complexCoordHopfCircle (z : Circle) : HopfCircle :=
  ⟨⟨z.val.re, 0, 0, z.val.im⟩, by
      rw [Quaternion.normSq_def']
      simpa [Complex.normSq_apply, pow_two] using z.normSq_coe,
    by simp, by simp⟩

/-- The quaternionic circle subgroup is homeomorphic to the usual complex unit
circle, through the real and `k` coordinates. -/
noncomputable def hopfCircleComplexHomeomorph : HopfCircle ≃ₜ Circle where
  toEquiv :=
    { toFun := hopfCircleComplexCoord
      invFun := complexCoordHopfCircle
      left_inv := by
        intro u
        apply Subtype.ext
        ext
        · simp [hopfCircleComplexCoord, complexCoordHopfCircle]
        · simpa [hopfCircleComplexCoord, complexCoordHopfCircle] using
            u.property.2.1.symm
        · simpa [hopfCircleComplexCoord, complexCoordHopfCircle] using
            u.property.2.2.symm
        · simp [hopfCircleComplexCoord, complexCoordHopfCircle]
      right_inv := by
        intro z
        apply Circle.ext
        apply Complex.ext <;> simp [hopfCircleComplexCoord, complexCoordHopfCircle] }
  continuous_toFun := by
    have hraw : Continuous (fun u : HopfCircle =>
        (⟨u.val.re, u.val.imK⟩ : ℂ)) := by
      have hcoord : (fun u : HopfCircle => (⟨u.val.re, u.val.imK⟩ : ℂ)) =
          fun u => (u.val.re : ℂ) + (u.val.imK : ℂ) * Complex.I := by
        funext u
        apply Complex.ext <;> simp
      rw [hcoord]
      exact
        (Complex.continuous_ofReal.comp
          (Quaternion.continuous_re.comp continuous_subtype_val)).add
          ((Complex.continuous_ofReal.comp
            (Quaternion.continuous_imK.comp continuous_subtype_val)).mul continuous_const)
    exact hraw.subtype_mk fun u => (hopfCircleComplexCoord u).property
  continuous_invFun := by
    have htuple : Continuous (fun z : Circle =>
        (WithLp.toLp 2 (fun i : Fin 4 => ![z.val.re, 0, 0, z.val.im] i) :
          EuclideanSpace ℝ (Fin 4))) := by
      exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
        (continuous_pi fun i : Fin 4 => by
          fin_cases i
          · exact Complex.continuous_re.comp continuous_subtype_val
          · exact continuous_const
          · exact continuous_const
          · exact Complex.continuous_im.comp continuous_subtype_val)
    have hraw : Continuous (fun z : Circle =>
        (⟨z.val.re, 0, 0, z.val.im⟩ : Quaternion ℝ)) := by
      change Continuous (fun z : Circle =>
        Quaternion.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 (fun i : Fin 4 => ![z.val.re, 0, 0, z.val.im] i)))
      exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp htuple
    exact hraw.subtype_mk fun z => (complexCoordHopfCircle z).property

/-- View `HopfCircle` as the quotient circle `AddCircle (2π)` by identifying
its real and `k` coordinates with the complex unit circle. -/
noncomputable def hopfCircleAddCircleHomeomorph :
    AddCircle (2 * Real.pi) ≃ₜ HopfCircle :=
  AddCircle.homeomorphCircle'.trans hopfCircleComplexHomeomorph.symm

/-- The quotient-circle homeomorphism agrees with the cosine–sine
parametrization on real angles. -/
theorem hopfCircleAddCircleHomeomorph_coe (θ : ℝ) :
    hopfCircleAddCircleHomeomorph (θ : AddCircle (2 * Real.pi)) = hopfCircleOfAngle θ := by
  apply Subtype.ext
  ext <;>
    simp [hopfCircleAddCircleHomeomorph, hopfCircleComplexHomeomorph,
      complexCoordHopfCircle, hopfCircleOfAngle, circleElem,
      AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The cosine–sine parametrization of the equator in the fixed sphere
coordinates used by `hopfMap`. -/
noncomputable def hopfEquatorAnglePoint (θ : ℝ) : HopfSphere2Equator := by
  refine ⟨⟨![Real.cos θ, Real.sin θ, 0], ?_⟩, ?_⟩
  · change Real.cos θ ^ 2 + Real.sin θ ^ 2 + 0 ^ 2 = 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · rfl

/-- The angle parameterization of the equator is the inverse clutching
coordinate at angle `θ - π/2`. -/
theorem hopfEquatorPointOfCircle_angle (θ : ℝ) :
    hopfEquatorPointOfCircle (hopfCircleOfAngle (θ - Real.pi / 2)) =
      hopfEquatorAnglePoint θ := by
  apply Subtype.ext
  apply Subtype.ext
  change ![-Real.sin (θ - Real.pi / 2), Real.cos (θ - Real.pi / 2), 0] =
    ![Real.cos θ, Real.sin θ, 0]
  funext i
  fin_cases i
  · simp [Real.sin_sub]
  · simp [Real.cos_sub]
  · rfl

/-- In the standard angular coordinates, the Hopf clutching function is a
constant phase shift; this equation gives its explicit real-valued lift. -/
theorem hopfEquatorTransition_angle (θ : ℝ) :
    hopfEquatorTransition (hopfEquatorAnglePoint θ) =
      hopfCircleOfAngle (θ - Real.pi / 2) := by
  rw [← hopfEquatorPointOfCircle_angle θ]
  exact hopfEquatorTransition_pointOfCircle _

/-- The lifted clutching angle advances by one full turn when the equator
parameter advances by one full turn. -/
theorem hopfEquatorTransition_angle_lift_period (θ : ℝ) :
    (θ + 2 * Real.pi - Real.pi / 2) = (θ - Real.pi / 2) + 2 * Real.pi := by
  ring

/-- Addition of real angles agrees with multiplication in the represented
Hopf-circle subgroup. -/
theorem hopfCircleOfAngle_add (θ φ : ℝ) :
    hopfCircleOfAngle (θ + φ) = hopfCircleOfAngle θ * hopfCircleOfAngle φ := by
  apply Subtype.ext
  change circleElem (θ + φ) = circleElem θ * circleElem φ
  ext <;>
    simp [circleElem, Real.cos_add, Real.sin_add]; ring

@[simp] theorem hopfCircleOfAngle_zero : hopfCircleOfAngle 0 = (1 : HopfCircle) := by
  apply Subtype.ext
  change (⟨Real.cos 0, 0, 0, Real.sin 0⟩ : Quaternion ℝ) = 1
  simp
  rfl

/-- The phase-coordinate homeomorphism differs from the clutching chart by the
constant phase `π/2`, canceling the clutching lift's `-π/2` offset. -/
noncomputable def hopfEquatorPhaseHomeomorph : HopfSphere2Equator ≃ₜ HopfCircle :=
  hopfEquatorTransitionHomeomorph.trans
    (Homeomorph.mulRight (hopfCircleOfAngle (Real.pi / 2)))

/-- In the phase coordinates, the equator's angle is preserved exactly. -/
theorem hopfEquatorPhaseHomeomorph_angle (θ : ℝ) :
    hopfEquatorPhaseHomeomorph (hopfEquatorAnglePoint θ) = hopfCircleOfAngle θ := by
  change hopfEquatorTransition (hopfEquatorAnglePoint θ) *
      hopfCircleOfAngle (Real.pi / 2) = hopfCircleOfAngle θ
  rw [hopfEquatorTransition_angle, ← hopfCircleOfAngle_add]
  congr 1
  ring

/-- The equator itself, in its phase coordinate, is identified with the
quotient circle `AddCircle (2π)`. -/
noncomputable def hopfEquatorAddCircleHomeomorph :
    AddCircle (2 * Real.pi) ≃ₜ HopfSphere2Equator :=
  hopfCircleAddCircleHomeomorph.trans hopfEquatorPhaseHomeomorph.symm

/-- In the quotient-circle coordinate, the equator parametrization is the
usual angle class. -/
theorem hopfEquatorAddCircleHomeomorph_coe (θ : ℝ) :
    hopfEquatorAddCircleHomeomorph (θ : AddCircle (2 * Real.pi)) =
      hopfEquatorAnglePoint θ := by
  apply hopfEquatorPhaseHomeomorph.injective
  simp [hopfEquatorAddCircleHomeomorph, hopfCircleAddCircleHomeomorph_coe,
    hopfEquatorPhaseHomeomorph_angle]

/-- The equatorial clutching map, transported to the angle quotient, is a
homeomorphism of `AddCircle (2π)`. -/
noncomputable def hopfEquatorTransitionAddCircleHomeomorph :
    AddCircle (2 * Real.pi) ≃ₜ AddCircle (2 * Real.pi) :=
  hopfEquatorAddCircleHomeomorph.trans
    (hopfEquatorTransitionHomeomorph.trans hopfCircleAddCircleHomeomorph.symm)

/-- On real angle representatives, the transported clutching map subtracts
`π/2`. -/
theorem hopfEquatorTransitionAddCircleHomeomorph_coe (θ : ℝ) :
    hopfEquatorTransitionAddCircleHomeomorph (θ : AddCircle (2 * Real.pi)) =
      ((θ - Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by
  change hopfCircleAddCircleHomeomorph.symm
    (hopfEquatorTransition (hopfEquatorAddCircleHomeomorph
      (θ : AddCircle (2 * Real.pi)))) = _
  rw [hopfEquatorAddCircleHomeomorph_coe, hopfEquatorTransition_angle]
  apply hopfCircleAddCircleHomeomorph.injective
  simpa using (hopfCircleAddCircleHomeomorph_coe (θ - Real.pi / 2)).symm

/-- The clutching map sends the equator loop based at angle `π/2` to a loop
based at zero in the quotient-circle coordinate. -/
noncomputable def hopfEquatorTransitionLoop :
    Path (0 : AddCircle (2 * Real.pi)) 0 := by
  let f := hopfEquatorTransitionAddCircleHomeomorph
  have hbase : f ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    change hopfEquatorTransitionAddCircleHomeomorph
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = 0
    rw [hopfEquatorTransitionAddCircleHomeomorph_coe]
    simp
  exact (AddCircle.zsmulLoop (2 * Real.pi) (Real.pi / 2) 1).map f.continuous
    |>.cast hbase.symm hbase.symm

/-- In the angle quotient, the clutching image of one equator circuit is the
standard once-winding loop. -/
theorem hopfEquatorTransitionLoop_eq_zsmulLoop :
    hopfEquatorTransitionLoop = AddCircle.zsmulLoop (2 * Real.pi) 0 1 := by
  ext t
  simp only [hopfEquatorTransitionLoop, Path.cast_coe, Path.map_coe,
    Function.comp_apply, AddCircle.zsmulLoop_apply, one_zsmul]
  rw [← AddCircle.coe_add (2 * Real.pi) (t * (2 * Real.pi)) (Real.pi / 2 : ℝ)]
  rw [hopfEquatorTransitionAddCircleHomeomorph_coe]
  congr 1
  ring

/-- The Hopf clutching loop has winding number one. -/
theorem hopfEquatorTransitionLoop_windingNumber :
    AddCircle.windingNumber (x := (0 : AddCircle (2 * Real.pi)))
      (.of (.mk hopfEquatorTransitionLoop)) = 1 := by
  rw [hopfEquatorTransitionLoop_eq_zsmulLoop]
  exact AddCircle.windingNumber_zsmulLoop 0 1

/-- The equator angle parametrization is continuous as a map into the
subspace of the unit 2-sphere. -/
theorem continuous_hopfEquatorAnglePoint : Continuous hopfEquatorAnglePoint := by
  have hraw : Continuous (fun θ : ℝ =>
      (![Real.cos θ, Real.sin θ, 0] : Fin 3 → ℝ)) := by
    exact continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos
      · exact Real.continuous_sin
      · exact continuous_const
  have hsphere : Continuous (fun θ : ℝ => (hopfEquatorAnglePoint θ).val) :=
    hraw.subtype_mk fun θ => (hopfEquatorAnglePoint θ).val.property
  exact hsphere.subtype_mk fun θ => (hopfEquatorAnglePoint θ).property

/-- The standard cosine–sine parametrization of the Hopf circle is continuous. -/
theorem continuous_hopfCircleOfAngle : Continuous hopfCircleOfAngle := by
  have hcomp :
      (fun θ : ℝ => hopfEquatorTransition (hopfEquatorAnglePoint (θ + Real.pi / 2))) =
        hopfCircleOfAngle := by
    funext θ
    rw [hopfEquatorTransition_angle]
    congr 1
    ring
  rw [← hcomp]
  exact continuous_hopfEquatorTransition.comp
    (continuous_hopfEquatorAnglePoint.comp (continuous_id.add continuous_const))

/-- Left translation by any element of the Hopf circle is homotopic to the
identity. The homotopy follows the explicit cosine–sine path from that element
to the unit element. -/
noncomputable def hopfCircleLeftTranslationHomotopy (a : HopfCircle) :
    ContinuousMap.Homotopy (ContinuousMap.mulLeft a) (ContinuousMap.id HopfCircle) := by
  let θ := Classical.choose (hopfCircle_exists_angle a)
  have hθ : a.val = circleElem θ := Classical.choose_spec (hopfCircle_exists_angle a)
  have ha : hopfCircleOfAngle θ = a := by
    apply Subtype.ext
    exact hθ.symm
  have htime : Continuous (fun p : I × HopfCircle => (1 - (p.1 : ℝ)) * θ) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const
  refine
    { toFun := fun p : I × HopfCircle =>
          hopfCircleOfAngle ((1 - (p.1 : ℝ)) * θ) * p.2
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · exact continuous_hopfCircle_mul.comp
      ((continuous_hopfCircleOfAngle.comp htime).prodMk continuous_snd)
  · intro u
    change hopfCircleOfAngle ((1 - (0 : ℝ)) * θ) * u = a * u
    simp [ha]
  · intro u
    change hopfCircleOfAngle ((1 - (1 : ℝ)) * θ) * u = u
    simp

/-- The clutching map is homotopic to the phase-coordinate homeomorphism. The
homotopy removes its constant `-π/2` angular offset continuously. -/
noncomputable def hopfEquatorTransitionHomotopy :
    ContinuousMap.Homotopy
      ⟨hopfEquatorTransition, continuous_hopfEquatorTransition⟩
      ⟨hopfEquatorPhaseHomeomorph, hopfEquatorPhaseHomeomorph.continuous⟩ := by
  let timeAngle : I → ℝ := fun t => ((t : ℝ) - 1) * (Real.pi / 2)
  have htime : Continuous timeAngle :=
    (continuous_subtype_val.sub continuous_const).mul continuous_const
  refine
    { toFun := fun p : I × HopfSphere2Equator =>
        hopfEquatorPhaseHomeomorph p.2 * hopfCircleOfAngle (timeAngle p.1)
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · exact continuous_hopfCircle_mul.comp
      ((hopfEquatorPhaseHomeomorph.continuous.comp continuous_snd).prodMk
        (continuous_hopfCircleOfAngle.comp (htime.comp continuous_fst)))
  · intro v
    change (hopfEquatorTransition v * hopfCircleOfAngle (Real.pi / 2)) *
      hopfCircleOfAngle (((0 : ℝ) - 1) * (Real.pi / 2)) = hopfEquatorTransition v
    have hangle : Real.pi / 2 + ((0 : ℝ) - 1) * (Real.pi / 2) = 0 := by ring
    calc
      (hopfEquatorTransition v * hopfCircleOfAngle (Real.pi / 2)) *
          hopfCircleOfAngle (((0 : ℝ) - 1) * (Real.pi / 2)) =
          hopfEquatorTransition v *
            hopfCircleOfAngle (Real.pi / 2 + ((0 : ℝ) - 1) * (Real.pi / 2)) := by
              rw [mul_assoc, ← hopfCircleOfAngle_add]
      _ = hopfEquatorTransition v := by rw [hangle, hopfCircleOfAngle_zero, mul_one]
  · intro v
    change hopfEquatorPhaseHomeomorph v * hopfCircleOfAngle
      (((1 : ℝ) - 1) * (Real.pi / 2)) = hopfEquatorPhaseHomeomorph v
    simp

/-- In north coordinates, the south section is given by the transition element. -/
theorem northCoordinates_southSection (v : HopfSphere2Overlap) :
    northLocalCoordinates (southSectionOverNorth v) =
      (overlapNorthBase v, hopfTransitionNorthSouth v) := by
  apply Prod.ext
  · apply Subtype.ext
    change hopfSphereMap (secNotSouthOnSphere (overlapSouthBase v)) = v.val
    exact hopfSphereMap_secNotSouthOnSphere (overlapSouthBase v)
  · rfl

/-- On the overlap, converting a south-trivialized point to north coordinates
left-multiplies its circle coordinate by the transition element. -/
theorem northCoordinates_southAction (v : HopfSphere2Overlap) (u : HopfCircle) :
    northLocalCoordinates
        (hopfCircleActionOverNorth (southSectionOverNorth v) u) =
      (overlapNorthBase v, hopfTransitionNorthSouth v * u) := by
  have h := northCoordinates_southSection v
  calc
    northLocalCoordinates (hopfCircleActionOverNorth (southSectionOverNorth v) u) =
        (northChartBase (southSectionOverNorth v).val
          (southSectionOverNorth v).property,
          northFiberCoordinate (southSectionOverNorth v).val
            (southSectionOverNorth v).property * u) :=
      northLocalCoordinates_action (southSectionOverNorth v) u
    _ = (overlapNorthBase v, hopfTransitionNorthSouth v * u) := by
      have hcoords :
          (northChartBase (southSectionOverNorth v).val
              (southSectionOverNorth v).property,
            northFiberCoordinate (southSectionOverNorth v).val
              (southSectionOverNorth v).property) =
            (overlapNorthBase v, hopfTransitionNorthSouth v) := by
        simpa only [northLocalCoordinates] using h
      have hbase : northChartBase (southSectionOverNorth v).val
          (southSectionOverNorth v).property = overlapNorthBase v :=
        congrArg Prod.fst hcoords
      have hfiber : northFiberCoordinate (southSectionOverNorth v).val
          (southSectionOverNorth v).property = hopfTransitionNorthSouth v :=
        congrArg Prod.snd hcoords
      apply Prod.ext
      · exact hbase
      · rw [hfiber]

/-- The reverse transition is the inverse circle element. -/
noncomputable def hopfTransitionSouthNorth (v : HopfSphere2Overlap) : HopfCircle :=
  southFiberCoordinate (secNotNorthOnSphere (overlapNorthBase v)) (by
    rw [hopfSphereMap_secNotNorthOnSphere]
    exact v.property.2)

/-- The reverse transition is the relative quaternion in the opposite order. -/
theorem hopfTransitionSouthNorth_val (v : HopfSphere2Overlap) :
    (hopfTransitionSouthNorth v).val =
      star (secNotSouthOnSphere (overlapSouthBase v)).val *
        (secNotNorthOnSphere (overlapNorthBase v)).val := by
  dsimp only [hopfTransitionSouthNorth]
  rw [southFiberCoordinate_val]
  have hbase :
      southChartBase (secNotNorthOnSphere (overlapNorthBase v))
        (by rw [hopfSphereMap_secNotNorthOnSphere]; exact v.property.2) =
      overlapSouthBase v := by
    apply Subtype.ext
    exact hopfSphereMap_secNotNorthOnSphere (overlapNorthBase v)
  rw [hbase]

/-- The reverse transition is continuous on the overlap. -/
theorem continuous_hopfTransitionSouthNorth :
    Continuous hopfTransitionSouthNorth := by
  exact continuous_snd.comp
    (continuous_southLocalCoordinates.comp continuous_northSectionOverSouth)

/-- In south coordinates, the north section is given by the reverse transition. -/
theorem southCoordinates_northSection (v : HopfSphere2Overlap) :
    southLocalCoordinates (northSectionOverSouth v) =
      (overlapSouthBase v, hopfTransitionSouthNorth v) := by
  apply Prod.ext
  · apply Subtype.ext
    change hopfSphereMap (secNotNorthOnSphere (overlapNorthBase v)) = v.val
    exact hopfSphereMap_secNotNorthOnSphere (overlapNorthBase v)
  · rfl

/-- On the overlap, converting a north-trivialized point to south coordinates
left-multiplies its circle coordinate by the reverse transition element. -/
theorem southCoordinates_northAction (v : HopfSphere2Overlap) (u : HopfCircle) :
    southLocalCoordinates
        (hopfCircleActionOverSouth (northSectionOverSouth v) u) =
      (overlapSouthBase v, hopfTransitionSouthNorth v * u) := by
  have h := southCoordinates_northSection v
  calc
    southLocalCoordinates (hopfCircleActionOverSouth (northSectionOverSouth v) u) =
        (southChartBase (northSectionOverSouth v).val
          (northSectionOverSouth v).property,
          southFiberCoordinate (northSectionOverSouth v).val
            (northSectionOverSouth v).property * u) :=
      southLocalCoordinates_action (northSectionOverSouth v) u
    _ = (overlapSouthBase v, hopfTransitionSouthNorth v * u) := by
      have hcoords :
          (southChartBase (northSectionOverSouth v).val
              (northSectionOverSouth v).property,
            southFiberCoordinate (northSectionOverSouth v).val
              (northSectionOverSouth v).property) =
            (overlapSouthBase v, hopfTransitionSouthNorth v) := by
        simpa only [southLocalCoordinates] using h
      have hbase : southChartBase (northSectionOverSouth v).val
          (northSectionOverSouth v).property = overlapSouthBase v :=
        congrArg Prod.fst hcoords
      have hfiber : southFiberCoordinate (northSectionOverSouth v).val
          (northSectionOverSouth v).property = hopfTransitionSouthNorth v :=
        congrArg Prod.snd hcoords
      apply Prod.ext
      · exact hbase
      · rw [hfiber]

/-- The two transition elements compose to the identity. -/
theorem hopfTransitionNorthSouth_mul_southNorth (v : HopfSphere2Overlap) :
    hopfTransitionNorthSouth v * hopfTransitionSouthNorth v = 1 := by
  let n : HopfSphere3 := secNotNorthOnSphere (overlapNorthBase v)
  let s : HopfSphere3 := secNotSouthOnSphere (overlapSouthBase v)
  have hns : (hopfSphereMap s).val 2 ≠ 1 := by
    rw [hopfSphereMap_secNotSouthOnSphere]
    exact v.property.1
  have hsn : (hopfSphereMap n).val 2 ≠ -1 := by
    rw [hopfSphereMap_secNotNorthOnSphere]
    exact v.property.2
  have hbaseN : northChartBase s hns = overlapNorthBase v := by
    apply Subtype.ext
    exact hopfSphereMap_secNotSouthOnSphere (overlapSouthBase v)
  have hbaseS : southChartBase n hsn = overlapSouthBase v := by
    apply Subtype.ext
    exact hopfSphereMap_secNotNorthOnSphere (overlapNorthBase v)
  have hforward : hopfCircleAction n (hopfTransitionNorthSouth v) = s := by
    have h := northFiberCoordinate_reconstruct s hns
    rw [hbaseN] at h
    simpa only [hopfTransitionNorthSouth, n, s] using h
  have hbackward : hopfCircleAction s (hopfTransitionSouthNorth v) = n := by
    have h := southFiberCoordinate_reconstruct n hsn
    rw [hbaseS] at h
    simpa only [hopfTransitionSouthNorth, n, s] using h
  apply hopfCircleAction_injective_right n
  calc
    hopfCircleAction n
        (hopfTransitionNorthSouth v * hopfTransitionSouthNorth v) =
        hopfCircleAction (hopfCircleAction n (hopfTransitionNorthSouth v))
          (hopfTransitionSouthNorth v) := (hopfCircleAction_mul n _ _).symm
    _ = hopfCircleAction s (hopfTransitionSouthNorth v) := by rw [hforward]
    _ = n := hbackward
    _ = hopfCircleAction n 1 := (hopfCircleAction_one n).symm

/-- The reverse transition composes in the opposite order to the identity. -/
theorem hopfTransitionSouthNorth_mul_northSouth (v : HopfSphere2Overlap) :
    hopfTransitionSouthNorth v * hopfTransitionNorthSouth v = 1 := by
  have h := hopfTransitionNorthSouth_mul_southNorth v
  have hinv : hopfTransitionSouthNorth v = (hopfTransitionNorthSouth v)⁻¹ := by
    calc
      hopfTransitionSouthNorth v = 1 * hopfTransitionSouthNorth v := (one_mul _).symm
      _ = ((hopfTransitionNorthSouth v)⁻¹ * hopfTransitionNorthSouth v) *
          hopfTransitionSouthNorth v := by rw [inv_mul_cancel]
      _ = (hopfTransitionNorthSouth v)⁻¹ *
          (hopfTransitionNorthSouth v * hopfTransitionSouthNorth v) := by rw [mul_assoc]
      _ = (hopfTransitionNorthSouth v)⁻¹ * 1 := by rw [h]
      _ = (hopfTransitionNorthSouth v)⁻¹ := mul_one _
  rw [hinv, inv_mul_cancel]

/-- Every point over the south chart is the section value times one circle element. -/
theorem southChart_fiber_decomposition (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ -1) :
    ∃ u : HopfCircle,
      hopfCircleAction (secNotSouthOnSphere (southChartBase q hne)) u = q :=
  ⟨southFiberCoordinate q hne, southFiberCoordinate_reconstruct q hne⟩

/-- The south-chart circle coordinate is unique. -/
theorem southChart_fiber_decomposition_unique (q : HopfSphere3)
    (hne : (hopfSphereMap q).val 2 ≠ -1) :
    ∃! u : HopfCircle,
      hopfCircleAction (secNotSouthOnSphere (southChartBase q hne)) u = q := by
  refine ⟨southFiberCoordinate q hne, southFiberCoordinate_reconstruct q hne, ?_⟩
  intro u hu
  apply hopfCircleAction_injective_right _
    (hu.trans (southFiberCoordinate_reconstruct q hne).symm)

/-- Global surjectivity of `hopfMap : S³ → S²`. -/
theorem hopfMap_surjective_S2 {v : Fin 3 → ℝ}
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    ∃ q : Quaternion ℝ, q.normSq = 1 ∧ hopfMap q = v := by
  by_cases h : v 2 = 1
  · exact ⟨secNotSouth v, secNotSouth_valid hv (by rw [h]; norm_num)⟩
  · exact ⟨secNotNorth v, secNotNorth_valid hv h⟩

end InfoGeometry.Topology.QuaternionicHopfFiberExactness
