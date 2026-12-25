/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechLattice
import InfoGeometry.Combinatorics.LeechEvenIntegral
import Mathlib.Tactic

/-!
# Lorentzian Even Unimodular Lattice II_{1,25} and Null-Vector Reduction to Λ₂₄

Constructs the hyperbolic even integral lattice carrier `II125 = numeratorAddSubgroup × ℤ × ℤ`
(corresponding to `Λ₂₄ ⊕ II_{1,1}`) with exact integral Lorentzian inner product
`⟨x, y⟩ = (innerNumerator x.1.1 y.1.1) / 8 - x.2.1 * y.2.2 - x.2.2 * y.2.1`.

Proves bilinear and even-norm laws, exhibits the primitive isotropic Weyl vector
`weylNull = (0, 1, 0)` with dual `weylDual = (0, 0, 1)`, constructs the additive isomorphism
`(weylPerp ⧸ weylLine) ≃+ numeratorAddSubgroup` showing that fixing a null vector reduces
`II_{1,25}` back to the positive-definite Leech numerator lattice with minimum norm 4
away from the null line, and constructs norm-preserving Eichler shifts fixing `weylNull`.
-/

namespace InfoGeometry.Combinatorics.LorentzianLeechII125

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open scoped BigOperators

set_option autoImplicit false

/-- Carrier of the Lorentzian extension `Λ₂₄ ⊕ II_{1,1}` using the Leech numerator subgroup. -/
abbrev II125 := numeratorAddSubgroup × ℤ × ℤ

/-- Integral Lorentzian bilinear pairing on `II125`. -/
def lorentzInner (x y : II125) : ℤ :=
  innerNumerator x.1.1 y.1.1 / 8 - x.2.1 * y.2.2 - x.2.2 * y.2.1

/-- Lorentzian squared norm `⟨x, x⟩` on `II125`. -/
def lorentzNormSq (x : II125) : ℤ :=
  lorentzInner x x

theorem leechInnerDiv8_spec {a b : IntegerWord24} (ha : a ∈ numerator) (hb : b ∈ numerator) :
    8 * (innerNumerator a b / 8) = innerNumerator a b :=
  Int.mul_ediv_cancel' (leech_eight_dvd_inner ha hb)

theorem innerNumerator_zero_left (b : IntegerWord24) :
    innerNumerator 0 b = 0 := by
  simp [innerNumerator]

theorem innerNumerator_add_left (a b c : IntegerWord24) :
    innerNumerator (a + b) c = innerNumerator a c + innerNumerator b c := by
  simp only [innerNumerator, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem innerNumerator_neg_left (a b : IntegerWord24) :
    innerNumerator (-a) b = -innerNumerator a b := by
  simp only [innerNumerator, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem innerNumerator_zsmul_left (k : ℤ) (a b : IntegerWord24) :
    innerNumerator (k • a) b = k * innerNumerator a b := by
  simp only [innerNumerator, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem leechInnerDiv8_add_left {a b c : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) (hc : c ∈ numerator) :
    innerNumerator (a + b) c / 8 = innerNumerator a c / 8 + innerNumerator b c / 8 := by
  have hab : a + b ∈ numerator := add_mem_numerator ha hb
  have h1 := leechInnerDiv8_spec ha hc
  have h2 := leechInnerDiv8_spec hb hc
  have h12 := leechInnerDiv8_spec hab hc
  have hadd := innerNumerator_add_left a b c
  omega

theorem leechInnerDiv8_zsmul_left (k : ℤ) {a b : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) :
    innerNumerator (k • a) b / 8 = k * (innerNumerator a b / 8) := by
  obtain ⟨d, hd⟩ := leech_eight_dvd_inner ha hb
  rw [innerNumerator_zsmul_left, hd]
  have hkd : k * (8 * d) = 8 * (k * d) := by ring
  rw [hkd, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]

theorem lorentzInner_symm (x y : II125) :
    lorentzInner x y = lorentzInner y x := by
  simp only [lorentzInner, innerNumerator_comm]
  ring

theorem lorentzInner_zero_left (y : II125) :
    lorentzInner 0 y = 0 := by
  simp [lorentzInner, innerNumerator_zero_left]

theorem lorentzInner_zero_right (x : II125) :
    lorentzInner x 0 = 0 := by
  rw [lorentzInner_symm, lorentzInner_zero_left]

theorem lorentzInner_add_left (x y z : II125) :
    lorentzInner (x + y) z = lorentzInner x z + lorentzInner y z := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  rcases z with ⟨z1, z2, z3⟩
  simp only [lorentzInner, Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]
  rw [leechInnerDiv8_add_left x1.2 y1.2 z1.2]
  ring

theorem lorentzInner_add_right (x y z : II125) :
    lorentzInner x (y + z) = lorentzInner x y + lorentzInner x z := by
  rw [lorentzInner_symm, lorentzInner_add_left, lorentzInner_symm y x, lorentzInner_symm z x]

theorem lorentzInner_neg_left (x y : II125) :
    lorentzInner (-x) y = -lorentzInner x y := by
  rcases x with ⟨x1, x2, x3⟩
  rcases y with ⟨y1, y2, y3⟩
  simp only [lorentzInner, Prod.fst_neg, Prod.snd_neg, AddSubgroup.coe_neg, innerNumerator_neg_left]
  obtain ⟨k, hk⟩ := leech_eight_dvd_inner x1.2 y1.2
  rw [hk]
  have hneg : -(8 * k) = 8 * (-k) := by ring
  rw [hneg, Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide)]
  ring

theorem lorentzNormSq_even (x : II125) : Even (lorentzNormSq x) := by
  rcases x with ⟨x1, x2, x3⟩
  simp only [lorentzNormSq, lorentzInner]
  have h16 : (16 : ℤ) ∣ innerNumerator x1.1 x1.1 := by
    change (16 : ℤ) ∣ LeechLattice.normSqNumerator x1.1
    exact leech_sixteen_dvd_normSq x1.2
  obtain ⟨k, hk⟩ := h16
  rw [hk]
  have h8 : 16 * k = 8 * (2 * k) := by ring
  rw [h8, Int.mul_ediv_cancel_left _ (by decide)]
  refine ⟨k - x2 * x3, ?_⟩
  ring

/-- Primitive isotropic Weyl vector `(0, 1, 0)` in `II125`. -/
def weylNull : II125 := (0, 1, 0)

/-- Dual isotropic vector `(0, 0, 1)` pairing to `-1` with `weylNull`. -/
def weylDual : II125 := (0, 0, 1)

theorem lorentzNormSq_weylNull : lorentzNormSq weylNull = 0 := by
  simp [lorentzNormSq, lorentzInner, weylNull, innerNumerator_zero_left]

theorem lorentzNormSq_weylDual : lorentzNormSq weylDual = 0 := by
  simp [lorentzNormSq, lorentzInner, weylDual, innerNumerator_zero_left]

theorem lorentzInner_weylNull_weylDual : lorentzInner weylNull weylDual = -1 := by
  simp [lorentzInner, weylNull, weylDual, innerNumerator_zero_left]

/-- Rank-one operator defined by the primitive null vector `weylNull` and the
Lorentzian pairing. This is a linear shear direction, not the Drazin core
projection of the operator itself. -/
def weylNullShearOperator (x : II125) : II125 :=
  (lorentzInner weylNull x) • weylNull

/-- Coordinate form of the null shear in the chosen `Λ₂₄ ⊕ II₁,₁` carrier. -/
theorem weylNullShearOperator_apply (x : II125) :
    weylNullShearOperator x = (0, -x.2.2, 0) := by
  simp [weylNullShearOperator, lorentzInner, weylNull, innerNumerator_zero_left]

/-- The null shear is square-zero because its image lies on the null line. -/
theorem weylNullShearOperator_sq (x : II125) :
    weylNullShearOperator (weylNullShearOperator x) = 0 := by
  rw [weylNullShearOperator_apply]
  simp [weylNullShearOperator, lorentzInner, weylNull, innerNumerator_zero_left]

/-- Orthogonal complement `weylNull⊥ ⊆ II125`. -/
def weylPerp : AddSubgroup II125 where
  carrier := {x | lorentzInner weylNull x = 0}
  zero_mem' := lorentzInner_zero_right weylNull
  add_mem' {a b} hx hy := by
    change lorentzInner weylNull (a + b) = 0
    rw [lorentzInner_add_right]
    change lorentzInner weylNull a = 0 at hx
    change lorentzInner weylNull b = 0 at hy
    rw [hx, hy, add_zero]
  neg_mem' {a} hx := by
    change lorentzInner weylNull (-a) = 0
    change lorentzInner weylNull a = 0 at hx
    rw [lorentzInner_symm, lorentzInner_neg_left, lorentzInner_symm, hx, neg_zero]

theorem mem_weylPerp_iff (x : II125) : x ∈ weylPerp ↔ x.2.2 = 0 := by
  rcases x with ⟨x1, x2, x3⟩
  change lorentzInner (0, 1, 0) (x1, x2, x3) = 0 ↔ x3 = 0
  simp [lorentzInner, innerNumerator_zero_left]

/-- The kernel of the rank-one null shear is exactly the orthogonal complement
of its defining null vector. -/
theorem weylNullShearOperator_eq_zero_iff (x : II125) :
    weylNullShearOperator x = 0 ↔ x ∈ weylPerp := by
  rw [weylNullShearOperator_apply, mem_weylPerp_iff]
  simp

theorem weylNull_mem_weylPerp : weylNull ∈ weylPerp := by
  rw [mem_weylPerp_iff]
  rfl

/-- The null subgroup generated by `weylNull` inside `weylPerp`. -/
def weylLine : AddSubgroup weylPerp where
  carrier := {x | x.1.1 = 0}
  zero_mem' := rfl
  add_mem' hx hy := by
    change ((_ : weylPerp).1 + _).1 = 0
    simp only [Prod.fst_add] at *
    rw [hx, hy, add_zero]
  neg_mem' hx := by
    change (-(_ : weylPerp).1).1 = 0
    simp only [Prod.fst_neg] at *
    rw [hx, neg_zero]

theorem mem_weylLine_iff (x : weylPerp) :
    x ∈ weylLine ↔ ∃ k : ℤ, x.1 = k • weylNull := by
  rcases x with ⟨⟨x1, x2, x3⟩, hx⟩
  rw [mem_weylPerp_iff] at hx
  dsimp at hx
  subst hx
  constructor
  · intro h1
    change x1 = 0 at h1
    refine ⟨x2, ?_⟩
    ext <;> simp [h1, weylNull]
  · rintro ⟨k, hk⟩
    change x1 = 0
    have hfst := congrArg Prod.fst hk
    simpa [weylNull] using hfst

/-- Projection from `weylPerp` onto the Leech numerator lattice `Λ₂₄`. -/
private def weylPerpProj : weylPerp →+ numeratorAddSubgroup where
  toFun x := x.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem weylPerpProj_surjective : Function.Surjective weylPerpProj := by
  intro v
  refine ⟨⟨(v, 0, 0), (mem_weylPerp_iff (v, 0, 0)).mpr rfl⟩, rfl⟩

private theorem ker_weylPerpProj : weylPerpProj.ker = weylLine := by
  ext x
  rfl

/-- Null-vector reduction isomorphism `(weylNull⊥ / ℤ·weylNull) ≃+ Λ₂₄`. -/
noncomputable def nullReductionEquiv :
    (weylPerp ⧸ weylLine) ≃+ numeratorAddSubgroup :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_weylPerpProj.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective weylPerpProj weylPerpProj_surjective)

theorem lorentzInner_on_weylPerp (x y : weylPerp) :
    lorentzInner x.1 y.1 = innerNumerator x.1.1.1 y.1.1.1 / 8 := by
  have hx := (mem_weylPerp_iff x.1).mp x.2
  have hy := (mem_weylPerp_iff y.1).mp y.2
  simp [lorentzInner, hx, hy]

theorem lorentzNormSq_on_weylPerp (x : weylPerp) :
    lorentzNormSq x.1 = innerNumerator x.1.1.1 x.1.1.1 / 8 :=
  lorentzInner_on_weylPerp x x

theorem lorentzNormSq_ge_four_on_weylPerp {x : weylPerp} (hx : x ∉ weylLine) :
    4 ≤ lorentzNormSq x.1 := by
  rw [lorentzNormSq_on_weylPerp]
  have hne : x.1.1 ≠ 0 := hx
  have hne_word : x.1.1.1 ≠ 0 := fun h => hne (Subtype.ext h)
  have h32 : 32 ≤ innerNumerator x.1.1.1 x.1.1.1 := by
    change 32 ≤ LeechLattice.normSqNumerator x.1.1.1
    exact numerator_normSq_ge_32_of_ne_zero x.1.1.2 hne_word
  have h8 := leechInnerDiv8_spec x.1.1.2 x.1.1.2
  omega

/-- Eichler–Siegel isotropic translation along `λ ∈ Λ₂₄` preserving `lorentzNormSq` and fixing `weylNull`. -/
def eichlerShift (lam : numeratorAddSubgroup) (x : II125) : II125 :=
  (x.1 + x.2.2 • lam,
    x.2.1 + innerNumerator x.1.1 lam.1 / 8 +
      x.2.2 * (innerNumerator lam.1 lam.1 / 16),
    x.2.2)

theorem eichlerShift_weylNull (lam : numeratorAddSubgroup) :
    eichlerShift lam weylNull = weylNull := by
  simp [eichlerShift, weylNull, innerNumerator_zero_left]

theorem lorentzNormSq_eichlerShift (lam : numeratorAddSubgroup) (x : II125) :
    lorentzNormSq (eichlerShift lam x) = lorentzNormSq x := by
  rcases x with ⟨x1, x2, x3⟩
  simp only [lorentzNormSq, lorentzInner, eichlerShift]
  have h16 : (16 : ℤ) ∣ innerNumerator lam.1 lam.1 := by
    change (16 : ℤ) ∣ LeechLattice.normSqNumerator lam.1
    exact leech_sixteen_dvd_normSq lam.2
  obtain ⟨k, hk⟩ := h16
  have h8ll : innerNumerator lam.1 lam.1 / 8 = 2 * k := by
    rw [hk]
    have h8 : 16 * k = 8 * (2 * k) := by ring
    rw [h8, Int.mul_ediv_cancel_left _ (by decide)]
  have h16ll : innerNumerator lam.1 lam.1 / 16 = k := by
    rw [hk, Int.mul_ediv_cancel_left _ (by decide)]
  have hlam_mem : x3 • lam.1 ∈ numerator := (x3 • lam).2
  have hexp :
      innerNumerator (x1.1 + x3 • lam.1) (x1.1 + x3 • lam.1) / 8 =
        innerNumerator x1.1 x1.1 / 8 +
          2 * x3 * (innerNumerator x1.1 lam.1 / 8) +
          x3 * x3 * (2 * k) := by
    rw [leechInnerDiv8_add_left x1.2 hlam_mem (add_mem_numerator x1.2 hlam_mem)]
    have hr1 : innerNumerator x1.1 (x1.1 + x3 • lam.1) / 8 =
        innerNumerator x1.1 x1.1 / 8 + x3 * (innerNumerator x1.1 lam.1 / 8) := by
      rw [innerNumerator_comm, leechInnerDiv8_add_left x1.2 hlam_mem x1.2,
        leechInnerDiv8_zsmul_left x3 lam.2 x1.2, innerNumerator_comm lam.1 x1.1]
    have hr2 : innerNumerator (x3 • lam.1) (x1.1 + x3 • lam.1) / 8 =
        x3 * (innerNumerator x1.1 lam.1 / 8) + x3 * x3 * (2 * k) := by
      rw [leechInnerDiv8_zsmul_left x3 lam.2 (add_mem_numerator x1.2 hlam_mem),
        innerNumerator_comm, leechInnerDiv8_add_left x1.2 hlam_mem lam.2,
        leechInnerDiv8_zsmul_left x3 lam.2 lam.2, h8ll]
      ring
    rw [hr1, hr2]
    ring
  rw [show (x1 + x3 • lam).1 = x1.1 + x3 • lam.1 from rfl, hexp, h16ll]
  ring

end InfoGeometry.Combinatorics.LorentzianLeechII125
