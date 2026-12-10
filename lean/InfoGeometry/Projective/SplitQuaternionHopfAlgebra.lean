/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitQuaternionNorm
import InfoGeometry.Projective.NormalizedColumnGauge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Algebra of the native split-quaternionic Hopf map

The total space is the norm-one locus in `Q × Q`, with `Q` the existing
native split quaternion algebra. The base is the affine quadric
`t² + reducedNorm z = 1`. Projector fibers are proved to be free transitive
orbits of Mathlib's native `unitary Q` group. Polynomial sections of the
split norm supply two explicit rational local sections.

This file is algebraic. Topology and local triviality are established by the
separate bundle consumer.
-/

noncomputable section

namespace InfoGeometry.Projective.SplitQuaternionHopf

open InfoGeometry.Canonical.SplitCayleyDicksonEquiv
open Matrix

abbrev Q := SplitQuaternion
abbrev Gauge := unitary Q

def totalNorm (v : Q × Q) : ℝ := reducedNorm v.1 + reducedNorm v.2

abbrev Total := {v : Q × Q // totalNorm v = 1}
abbrev Base := {b : ℝ × Q // b.1 ^ 2 + reducedNorm b.2 = 1}

def action (v : Q × Q) (u : Q) : Q × Q := (v.1 * u, v.2 * u)

def pairing (v w : Q × Q) : Q := star v.1 * w.1 + star v.2 * w.2

theorem pairing_action_right (v w : Q × Q) (u : Q) :
    pairing v (action w u) = pairing v w * u := by
  simp [pairing, action, add_mul, mul_assoc]

theorem pairing_action_left (v w : Q × Q) (u : Q) :
    pairing (action v u) w = star u * pairing v w := by
  simp [pairing, action, star_mul, mul_add, mul_assoc]

theorem pairing_action (v w : Q × Q) (u t : Q) :
    pairing (action v u) (action w t) = star u * pairing v w * t := by
  rw [pairing_action_right, pairing_action_left]

def hopfRaw (v : Q × Q) : ℝ × Q :=
  (reducedNorm v.1 - reducedNorm v.2, (2 : ℝ) • (v.1 * star v.2))

theorem hopfRaw_norm (v : Q × Q) :
    (hopfRaw v).1 ^ 2 + reducedNorm (hopfRaw v).2 = totalNorm v ^ 2 := by
  simp only [hopfRaw, totalNorm, reducedNorm_smul, reducedNorm_mul, reducedNorm_star]
  ring

def hopf (v : Total) : Base :=
  ⟨hopfRaw v.val, by rw [hopfRaw_norm, v.property]; norm_num⟩

@[simp] theorem hopf_val (v : Total) : (hopf v).val = hopfRaw v.val := rfl

theorem totalNorm_action (v : Q × Q) (u : Q) :
    totalNorm (action v u) = totalNorm v * reducedNorm u := by
  simp only [totalNorm, action, reducedNorm_mul]
  ring

/-- The norm-one locus is not a compact-sphere carrier: its first split-quaternion
real coordinate is unbounded.  The witness uses the polynomial split-norm
section in the two factors, with norms `t` and `1 - t`. -/
theorem total_first_coordinate_unbounded :
    ∀ C : ℝ, ∃ v : Total, C < v.val.1.re := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  let t : ℝ := n
  let v : Total := ⟨(normSection t, normSection (1 - t)), by
    change reducedNorm (normSection t) + reducedNorm (normSection (1 - t)) = 1
    rw [reducedNorm_normSection, reducedNorm_normSection]
    ring⟩
  refine ⟨v, ?_⟩
  change C < (normSection t).re
  simp [normSection, t]
  nlinarith

/-- The image base quadric is itself noncompact in the scalar direction:
the Hopf image of the same norm-section family has scalar coordinate `2t - 1`. -/
theorem hopf_base_scalar_unbounded :
    ∀ C : ℝ, ∃ v : Total, C < (hopf v).val.1 := by
  intro C
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 1)
  let t : ℝ := n
  let v : Total := ⟨(normSection t, normSection (1 - t)), by
    change reducedNorm (normSection t) + reducedNorm (normSection (1 - t)) = 1
    rw [reducedNorm_normSection, reducedNorm_normSection]
    ring⟩
  have hcoord : (hopf v).val.1 = 2 * t - 1 := by
    change reducedNorm (normSection t) - reducedNorm (normSection (1 - t)) = _
    rw [reducedNorm_normSection, reducedNorm_normSection]
    ring
  refine ⟨v, ?_⟩
  rw [hcoord]
  have hC : C < (n : ℝ) := lt_of_le_of_lt (le_max_left C 1) hn
  have h1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right C 1) hn
  dsimp [t]
  nlinarith

@[simp] theorem action_one (v : Q × Q) : action v 1 = v := by
  simp [action]

theorem action_mul (v : Q × Q) (u w : Q) :
    action (action v u) w = action v (u * w) := by
  simp [action, mul_assoc]

def rightAction (v : Total) (u : Gauge) : Total :=
  ⟨action v.val u, by
    rw [totalNorm_action, v.property, (mem_unitary_iff u).mp u.property, one_mul]⟩

@[simp] theorem rightAction_val (v : Total) (u : Gauge) :
    (rightAction v u).val = action v.val u := rfl

@[simp] theorem rightAction_one (v : Total) : rightAction v 1 = v := by
  apply Subtype.ext
  exact action_one v.val

theorem rightAction_mul (v : Total) (u w : Gauge) :
    rightAction (rightAction v u) w = rightAction v (u * w) := by
  apply Subtype.ext
  exact action_mul v.val u w

/-- A right gauge action is a native left action of the opposite gauge group. -/
instance gaugeOppositeMulAction : MulAction Gaugeᵐᵒᵖ Total where
  smul u v := rightAction v (MulOpposite.unop u)
  one_smul v := rightAction_one v
  mul_smul u w v := by
    change rightAction v (MulOpposite.unop w * MulOpposite.unop u) =
      rightAction (rightAction v (MulOpposite.unop w)) (MulOpposite.unop u)
    exact (rightAction_mul v (MulOpposite.unop w) (MulOpposite.unop u)).symm

@[simp] theorem gaugeOpposite_smul (u : Gaugeᵐᵒᵖ) (v : Total) :
    u • v = rightAction v (MulOpposite.unop u) := rfl

/-- Conversion to the generic normalized-column theorem, preserving the native carrier. -/
def toColumn (v : Total) : NormalizedColumnGauge.NormalizedColumn (Fin 2) Q :=
  ⟨![v.val.1, v.val.2], by
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [star_mul_self, star_mul_self, ← map_add]
    change algebraMap ℝ Q (totalNorm v.val) = 1
    rw [v.property, map_one]⟩

theorem toColumn_injective : Function.Injective toColumn := by
  intro v w h
  apply Subtype.ext
  apply Prod.ext
  · have h0 := congrArg (fun c : NormalizedColumnGauge.NormalizedColumn (Fin 2) Q => c.val 0) h
    simpa [toColumn] using h0
  · have h1 := congrArg (fun c : NormalizedColumnGauge.NormalizedColumn (Fin 2) Q => c.val 1) h
    simpa [toColumn] using h1

def projector (v : Total) : Matrix (Fin 2) (Fin 2) Q :=
  NormalizedColumnGauge.projector (toColumn v)

theorem toColumn_rightAction (v : Total) (u : Gauge) :
    toColumn (rightAction v u) = NormalizedColumnGauge.rightMul (toColumn v) u := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [toColumn, rightAction, action, NormalizedColumnGauge.rightMul]

theorem pairing_toColumn (v w : Total) :
    NormalizedColumnGauge.pairing (toColumn v) (toColumn w) = pairing v.val w.val := by
  simp [NormalizedColumnGauge.pairing, toColumn, pairing, dotProduct, Fin.sum_univ_two]

@[simp] theorem pairing_self (v : Total) : pairing v.val v.val = 1 := by
  rw [← pairing_toColumn]
  exact NormalizedColumnGauge.pairing_self (toColumn v)

@[simp] theorem pairing_rightAction (v : Total) (u : Gauge) :
    pairing v.val (rightAction v u).val = (u : Q) := by
  rw [← pairing_toColumn, toColumn_rightAction]
  exact NormalizedColumnGauge.pairing_rightMul (toColumn v) u

/-- Equality of the quadratic Hopf coordinates is exactly equality of projectors. -/
theorem hopf_eq_iff_projector_eq (v w : Total) :
    hopf v = hopf w ↔ projector v = projector w := by
  constructor
  · intro h
    have ht := congrArg (fun b : Base => b.val.1) h
    have hz := congrArg (fun b : Base => b.val.2) h
    change reducedNorm v.val.1 - reducedNorm v.val.2 =
      reducedNorm w.val.1 - reducedNorm w.val.2 at ht
    have hv := v.property
    have hw := w.property
    change reducedNorm v.val.1 + reducedNorm v.val.2 = 1 at hv
    change reducedNorm w.val.1 + reducedNorm w.val.2 = 1 at hw
    have h1 : reducedNorm v.val.1 = reducedNorm w.val.1 := by linarith
    have h2 : reducedNorm v.val.2 = reducedNorm w.val.2 := by linarith
    have h12 : v.val.1 * star v.val.2 = w.val.1 * star w.val.2 := by
      have hhalf := congrArg (fun q : Q => (1 / 2 : ℝ) • q) hz
      simpa [hopf, hopfRaw, smul_smul] using hhalf
    have h21 : v.val.2 * star v.val.1 = w.val.2 * star w.val.1 := by
      simpa only [star_mul, star_star] using congrArg star h12
    funext i j
    fin_cases i <;> fin_cases j
    · change v.val.1 * star v.val.1 = w.val.1 * star w.val.1
      rw [mul_star_self, mul_star_self, h1]
    · exact h12
    · exact h21
    · change v.val.2 * star v.val.2 = w.val.2 * star w.val.2
      rw [mul_star_self, mul_star_self, h2]
  · intro hP
    have h1 := congrArg (fun P : Matrix (Fin 2) (Fin 2) Q => (P 0 0).re) hP
    have h2 := congrArg (fun P : Matrix (Fin 2) (Fin 2) Q => (P 1 1).re) hP
    have h12 := congrArg (fun P : Matrix (Fin 2) (Fin 2) Q => P 0 1) hP
    change reducedNorm v.val.1 = reducedNorm w.val.1 at h1
    change reducedNorm v.val.2 = reducedNorm w.val.2 at h2
    change v.val.1 * star v.val.2 = w.val.1 * star w.val.2 at h12
    apply Subtype.ext
    change hopfRaw v.val = hopfRaw w.val
    simp only [hopfRaw, h1, h2, h12]

@[simp] theorem hopf_rightAction (v : Total) (u : Gauge) :
    hopf (rightAction v u) = hopf v := by
  apply (hopf_eq_iff_projector_eq _ _).mpr
  unfold projector
  rw [toColumn_rightAction, NormalizedColumnGauge.projector_rightMul]

@[simp] theorem hopf_smul (u : Gaugeᵐᵒᵖ) (v : Total) : hopf (u • v) = hopf v :=
  hopf_rightAction v (MulOpposite.unop u)

theorem unitary_pairing {v w : Total} (h : hopf v = hopf w) :
    pairing v.val w.val ∈ unitary Q := by
  rw [← pairing_toColumn]
  exact NormalizedColumnGauge.pairing_mem_unitary
    ((hopf_eq_iff_projector_eq v w).mp h)

theorem action_pairing {v w : Total} (h : hopf v = hopf w) :
    action v.val (pairing v.val w.val) = w.val := by
  have hg := NormalizedColumnGauge.rightMul_pairing
    ((hopf_eq_iff_projector_eq v w).mp h)
  rw [pairing_toColumn] at hg
  apply Prod.ext
  · simpa [action, toColumn] using congrFun hg 0
  · simpa [action, toColumn] using congrFun hg 1

theorem rightAction_injective (v : Total) : Function.Injective (rightAction v) := by
  intro u w h
  apply Subtype.ext
  have hp := congrArg (fun x : Total => pairing v.val x.val) h
  simpa only [pairing_rightAction] using hp

theorem gaugeOpposite_smul_injective (v : Total) :
    Function.Injective (fun u : Gaugeᵐᵒᵖ => u • v) := by
  intro u w h
  apply MulOpposite.unop_injective
  exact rightAction_injective v h

/-- Full algebraic fiber characterization, including uniqueness of the gauge. -/
theorem sameHopf_iff_existsUnique_gauge (v w : Total) :
    hopf v = hopf w ↔ ∃! u : Gauge, rightAction v u = w := by
  constructor
  · intro h
    let u : Gauge := ⟨pairing v.val w.val, unitary_pairing h⟩
    have hu : rightAction v u = w := Subtype.ext (action_pairing h)
    exact ⟨u, hu, fun u' hu' => rightAction_injective v (hu'.trans hu.symm)⟩
  · rintro ⟨u, hu, _⟩
    rw [← hu, hopf_rightAction]

/-- Hopf equality is precisely the native gauge action's orbit relation. -/
theorem sameHopf_iff_exists_smul (v w : Total) :
    hopf v = hopf w ↔ ∃ u : Gaugeᵐᵒᵖ, u • v = w := by
  constructor
  · intro h
    obtain ⟨u, hu, _⟩ := (sameHopf_iff_existsUnique_gauge v w).mp h
    exact ⟨MulOpposite.op u, hu⟩
  · rintro ⟨u, hu⟩
    rw [← hu, hopf_smul]

/-- The unitary group is explicitly equivalent to every nonempty Hopf fiber. -/
def fiberEquiv (v : Total) : Gauge ≃ {w : Total // hopf w = hopf v} where
  toFun u := ⟨rightAction v u, hopf_rightAction v u⟩
  invFun w := ⟨pairing v.val w.val.val, unitary_pairing w.property.symm⟩
  left_inv u := by
    apply Subtype.ext
    exact pairing_rightAction v u
  right_inv w := by
    apply Subtype.ext
    exact Subtype.ext (action_pairing w.property.symm)

def northScalar (b : Base) : ℝ := (1 + b.val.1) / 2
def southScalar (b : Base) : ℝ := (1 - b.val.1) / 2

theorem north_add_south (b : Base) : northScalar b + southScalar b = 1 := by
  unfold northScalar southScalar
  ring

theorem north_sub_south (b : Base) : northScalar b - southScalar b = b.val.1 := by
  unfold northScalar southScalar
  ring

theorem base_norm_eq (b : Base) :
    reducedNorm b.val.2 = 4 * northScalar b * southScalar b := by
  have h := b.property
  unfold northScalar southScalar
  nlinarith

theorem north_or_south_ne_zero (b : Base) : northScalar b ≠ 0 ∨ southScalar b ≠ 0 := by
  have h := north_add_south b
  by_cases hn : northScalar b = 0
  · right
    intro hs
    rw [hn, hs] at h
    norm_num at h
  · exact Or.inl hn

def northSectionRaw (b : Base) : Q × Q :=
  (normSection (northScalar b),
    (2 * northScalar b)⁻¹ • (star b.val.2 * normSection (northScalar b)))

def southSectionRaw (b : Base) : Q × Q :=
  ((2 * southScalar b)⁻¹ • (b.val.2 * normSection (southScalar b)),
    normSection (southScalar b))

theorem norm_northSection_snd (b : Base) (hb : northScalar b ≠ 0) :
    reducedNorm (northSectionRaw b).2 = southScalar b := by
  simp only [northSectionRaw, reducedNorm_smul, reducedNorm_mul,
    reducedNorm_star, reducedNorm_normSection]
  rw [base_norm_eq]
  field_simp [hb]
  ring

theorem norm_southSection_fst (b : Base) (hb : southScalar b ≠ 0) :
    reducedNorm (southSectionRaw b).1 = northScalar b := by
  simp only [southSectionRaw, reducedNorm_smul, reducedNorm_mul,
    reducedNorm_normSection]
  rw [base_norm_eq]
  field_simp [hb]
  ring

theorem totalNorm_northSectionRaw (b : Base) (hb : northScalar b ≠ 0) :
    totalNorm (northSectionRaw b) = 1 := by
  change reducedNorm (normSection (northScalar b)) +
    reducedNorm (northSectionRaw b).2 = 1
  rw [reducedNorm_normSection, norm_northSection_snd b hb, north_add_south]

theorem totalNorm_southSectionRaw (b : Base) (hb : southScalar b ≠ 0) :
    totalNorm (southSectionRaw b) = 1 := by
  change reducedNorm (southSectionRaw b).1 +
    reducedNorm (normSection (southScalar b)) = 1
  rw [norm_southSection_fst b hb, reducedNorm_normSection, north_add_south]

theorem hopfRaw_northSectionRaw (b : Base) (hb : northScalar b ≠ 0) :
    hopfRaw (northSectionRaw b) = b.val := by
  apply Prod.ext
  · change reducedNorm (normSection (northScalar b)) -
      reducedNorm (northSectionRaw b).2 = b.val.1
    rw [reducedNorm_normSection, norm_northSection_snd b hb, north_sub_south]
  · change (2 : ℝ) • (normSection (northScalar b) *
      star ((2 * northScalar b)⁻¹ • (star b.val.2 * normSection (northScalar b)))) = b.val.2
    rw [QuaternionAlgebra.star_smul', star_mul, star_star,
      Algebra.mul_smul_comm, ← mul_assoc, mul_star_self,
      reducedNorm_normSection, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_smul, smul_smul]
    have hc : (2 : ℝ) * (2 * northScalar b)⁻¹ * northScalar b = 1 := by
      field_simp [hb]
    rw [hc, one_smul]

theorem hopfRaw_southSectionRaw (b : Base) (hb : southScalar b ≠ 0) :
    hopfRaw (southSectionRaw b) = b.val := by
  apply Prod.ext
  · change reducedNorm (southSectionRaw b).1 -
      reducedNorm (normSection (southScalar b)) = b.val.1
    rw [norm_southSection_fst b hb, reducedNorm_normSection, north_sub_south]
  · change (2 : ℝ) • (((2 * southScalar b)⁻¹ •
      (b.val.2 * normSection (southScalar b))) * star (normSection (southScalar b))) = b.val.2
    rw [smul_mul_assoc, mul_assoc, mul_star_self, reducedNorm_normSection,
      Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one,
      smul_smul, smul_smul]
    have hc : (2 : ℝ) * (2 * southScalar b)⁻¹ * southScalar b = 1 := by
      field_simp [hb]
    rw [hc, one_smul]

/-- Exchange of the two components covers a signed conjugation of the base. -/
def baseSwap (b : Base) : Base :=
  ⟨(-b.val.1, star b.val.2), by simpa only [neg_sq, reducedNorm_star] using b.property⟩

def totalSwap (v : Total) : Total :=
  ⟨v.val.swap, by simpa only [totalNorm, Prod.fst_swap, Prod.snd_swap, add_comm] using v.property⟩

@[simp] theorem northScalar_baseSwap (b : Base) : northScalar (baseSwap b) = southScalar b := by
  simp [northScalar, southScalar, baseSwap, sub_eq_add_neg]

@[simp] theorem southScalar_baseSwap (b : Base) : southScalar (baseSwap b) = northScalar b := by
  simp [northScalar, southScalar, baseSwap]

/-- Component exchange interchanges the two rational section formulas. -/
theorem northSectionRaw_baseSwap (b : Base) :
    northSectionRaw (baseSwap b) = (southSectionRaw b).swap := by
  unfold northSectionRaw southSectionRaw
  rw [northScalar_baseSwap]
  simp only [baseSwap, star_star, Prod.swap]

theorem southSectionRaw_baseSwap (b : Base) :
    southSectionRaw (baseSwap b) = (northSectionRaw b).swap := by
  unfold southSectionRaw northSectionRaw
  rw [southScalar_baseSwap]
  rfl

@[simp] theorem baseSwap_involutive (b : Base) : baseSwap (baseSwap b) = b := by
  apply Subtype.ext
  simp [baseSwap]

@[simp] theorem totalSwap_involutive (v : Total) : totalSwap (totalSwap v) = v := by
  apply Subtype.ext
  rfl

theorem hopf_totalSwap (v : Total) : hopf (totalSwap v) = baseSwap (hopf v) := by
  apply Subtype.ext
  apply Prod.ext
  · change reducedNorm v.val.2 - reducedNorm v.val.1 =
      -(reducedNorm v.val.1 - reducedNorm v.val.2)
    ring
  · change (2 : ℝ) • (v.val.2 * star v.val.1) =
      star ((2 : ℝ) • (v.val.1 * star v.val.2))
    rw [QuaternionAlgebra.star_smul', star_mul, star_star]

theorem totalSwap_rightAction (v : Total) (u : Gauge) :
    totalSwap (rightAction v u) = rightAction (totalSwap v) u := by
  apply Subtype.ext
  rfl

end InfoGeometry.Projective.SplitQuaternionHopf
