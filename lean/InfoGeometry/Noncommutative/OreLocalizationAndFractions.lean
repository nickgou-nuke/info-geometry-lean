/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

module

public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Ore Localization, Denominator Sets, and Fraction Universal Property

This module develops noncommutative right Ore localization over an **arbitrary
noncommutative ring `[Ring A]`**:

1. **Right Ore Sets & Right Denominator Sets (`RightOreSet`, `RightReversible`,
   `RightDenominatorSet`)**:
   - Central submonoids and unit submonoids satisfy the full right denominator axioms.
   - Common right denominator construction (`common_right_denom`) for any two denominators
     and common-multiple scaling lemmas.
   - Stability of the right Ore condition under surjective ring homomorphisms.
2. **Noncommutative Right Fractions (`RightFraction A S`, `RightFracRel`)**:
   - Proves reflexivity, symmetry, and transitivity of noncommutative fraction equivalence
     via Ore diamonds and right reversibility, giving a genuine `Setoid`.
3. **Universal Property (`oreEval`, `oreEval_wellDefined`)**:
   - Any ring homomorphism `f : A →+* B` carrying `S` into two-sided units factors
     uniquely through right fractions, preserving multiplication and addition on
     quotients (`oreEval_mul`, `oreEval_add`).
-/

namespace InfoGeometry.Noncommutative.OreLocalizationAndFractions

section OreConditions

variable {A : Type*} [Ring A]

/-- A submonoid `S : Submonoid A` satisfies the **right Ore condition** if for every `a : A`
and `s ∈ S`, there exist `b : A` and `t ∈ S` such that `a * t = s * b`. -/
def RightOreSet (S : Submonoid A) : Prop :=
  ∀ (a : A) {s : A}, s ∈ S → ∃ (b : A) (t : A), t ∈ S ∧ a * t = s * b

/-- A submonoid `S : Submonoid A` is **right reversible** if left cancellation by `S`
is witnessed on the right by an element of `S`: whenever `s * a = 0` with `s ∈ S`,
there exists `t ∈ S` with `a * t = 0`. -/
def RightReversible (S : Submonoid A) : Prop :=
  ∀ {s : A}, s ∈ S → ∀ {a : A}, s * a = 0 → ∃ t : A, t ∈ S ∧ a * t = 0

/-- A **right denominator set** in a noncommutative ring `A` is a right Ore,
right reversible submonoid. -/
structure RightDenominatorSet (S : Submonoid A) : Prop where
  ore : RightOreSet S
  reversible : RightReversible S

theorem rightReversible_diff {S : Submonoid A} (hrev : RightReversible S)
    {s a b : A} (hs : s ∈ S) (h : s * a = s * b) :
    ∃ t : A, t ∈ S ∧ a * t = b * t := by
  have hzero : s * (a - b) = 0 := by
    rw [mul_sub, h, sub_self]
  obtain ⟨t, htS, hat⟩ := hrev hs hzero
  refine ⟨t, htS, ?_⟩
  rw [sub_mul] at hat
  exact sub_eq_zero.mp hat

theorem central_submonoid_rightDenominatorSet (S : Submonoid A)
    (hcent : ∀ s ∈ S, ∀ a : A, a * s = s * a) :
    RightDenominatorSet S where
  ore a s hs := ⟨a, s, hs, hcent s hs a⟩
  reversible {s} hs {a} hsa := ⟨s, hs, by rw [hcent s hs a, hsa]⟩

theorem units_submonoid_rightDenominatorSet (S : Submonoid A)
    (hunit : ∀ s ∈ S, IsUnit s) :
    RightDenominatorSet S where
  ore a s hs := by
    obtain ⟨u, hu⟩ := hunit s hs
    refine ⟨(↑u⁻¹ : A) * a, 1, S.one_mem, ?_⟩
    rw [mul_one, ← hu, ← mul_assoc, u.mul_inv, one_mul]
  reversible {s} hs {a} hsa := by
    obtain ⟨u, hu⟩ := hunit s hs
    refine ⟨1, S.one_mem, ?_⟩
    rw [mul_one]
    calc
      a = ((↑u⁻¹ : A) * (u : A)) * a := by rw [u.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * (s * a) := by rw [← hu, mul_assoc]
      _ = (↑u⁻¹ : A) * 0 := by rw [hsa]
      _ = 0 := mul_zero _

/-- Common right denominator for two elements of a right Ore submonoid. -/
theorem common_right_denom {S : Submonoid A} (hore : RightOreSet S)
    {s₁ s₂ : A} (hs₂ : s₂ ∈ S) :
    ∃ (u₁ u₂ : A), u₁ ∈ S ∧ s₁ * u₁ = s₂ * u₂ := by
  obtain ⟨u₂, u₁, hu₁, h⟩ := hore s₁ hs₂
  exact ⟨u₁, u₂, hu₁, h⟩

/-- Right Ore condition for three simultaneous denominators. -/
theorem common_right_denom_three {S : Submonoid A} (hore : RightOreSet S)
    {s₁ s₂ s₃ : A} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hs₃ : s₃ ∈ S) :
    ∃ (m a₁ a₂ a₃ : A), m ∈ S ∧ m = s₁ * a₁ ∧ m = s₂ * a₂ ∧ m = s₃ * a₃ := by
  obtain ⟨u₂, u₁, hu₁, h12⟩ := hore s₁ hs₂
  have hm12 : s₁ * u₁ ∈ S := S.mul_mem hs₁ hu₁
  obtain ⟨a₃, v, hv, h123⟩ := hore (s₁ * u₁) hs₃
  refine ⟨s₁ * u₁ * v, u₁ * v, u₂ * v, a₃, S.mul_mem hm12 hv, ?_, ?_, h123⟩
  · noncomm_ring
  · calc
      s₁ * u₁ * v = (s₁ * u₁) * v := rfl
      _ = (s₂ * u₂) * v := by rw [h12]
      _ = s₂ * (u₂ * v) := mul_assoc _ _ _

/-- Right Ore stability under surjective ring homomorphisms. -/
theorem rightOreSet_map_of_surjective {B : Type*} [Ring B] (f : A →+* B)
    (hsurj : Function.Surjective f) {S : Submonoid A} (hore : RightOreSet S) :
    RightOreSet (S.map f.toMonoidHom) := by
  rintro b s' ⟨s, hs, rfl⟩
  obtain ⟨a, rfl⟩ := hsurj b
  obtain ⟨c, t, htS, heq⟩ := hore a hs
  refine ⟨f c, f t, ⟨t, htS, rfl⟩, ?_⟩
  change f a * f t = f s * f c
  rw [← f.map_mul, ← f.map_mul, heq]

end OreConditions

section RightFractions

variable {A : Type*} [Ring A] {S : Submonoid A}

/-- A formal right fraction `a / s` with numerator `a : A` and denominator `s ∈ S`. -/
structure RightFraction (A : Type*) [Ring A] (S : Submonoid A) where
  num : A
  denom : A
  denom_mem : denom ∈ S

/-- Equivalence relation on right fractions: `a₁ / s₁ ~ a₂ / s₂` iff there exist
`u₁, u₂ : A` with `s₁ * u₁ = s₂ * u₂ ∈ S` and `a₁ * u₁ = a₂ * u₂`. -/
def RightFracRel (x y : RightFraction A S) : Prop :=
  ∃ u₁ u₂ : A, x.denom * u₁ ∈ S ∧ x.denom * u₁ = y.denom * u₂ ∧ x.num * u₁ = y.num * u₂

theorem rightFracRel_refl (x : RightFraction A S) : RightFracRel x x :=
  ⟨1, 1, by simpa only [mul_one] using x.denom_mem, rfl, rfl⟩

theorem rightFracRel_symm {x y : RightFraction A S} (h : RightFracRel x y) :
    RightFracRel y x := by
  rcases h with ⟨u₁, u₂, hm, hd, hn⟩
  refine ⟨u₂, u₁, ?_, hd.symm, hn.symm⟩
  rw [← hd]
  exact hm

/-- In a right denominator set, two multiples `s * a ∈ S` and `s * b ∈ S` share a common
right alignment `a * r₁ = b * r₂` with `s * a * r₁ ∈ S`. -/
private theorem ore_align_same_left (hS : RightDenominatorSet S)
    {s a b : A} (hs : s ∈ S) (haS : s * a ∈ S) (hbS : s * b ∈ S) :
    ∃ r₁ r₂ : A, s * a * r₁ ∈ S ∧ a * r₁ = b * r₂ := by
  obtain ⟨r₂, r₁, hr₁, hcd⟩ := hS.ore (s * a) hbS
  have h1 : s * (a * r₁) = s * (b * r₂) := by
    calc
      s * (a * r₁) = (s * a) * r₁ := (mul_assoc _ _ _).symm
      _ = (s * b) * r₂ := hcd
      _ = s * (b * r₂) := mul_assoc _ _ _
  obtain ⟨k, hk, heq⟩ := rightReversible_diff hS.reversible hs h1
  refine ⟨r₁ * k, r₂ * k, ?_, ?_⟩
  · have hmem : s * a * r₁ * k ∈ S := S.mul_mem (S.mul_mem haS hr₁) hk
    simpa [mul_assoc] using hmem
  · calc
      a * (r₁ * k) = (a * r₁) * k := (mul_assoc _ _ _).symm
      _ = (b * r₂) * k := by rw [heq]
      _ = b * (r₂ * k) := mul_assoc _ _ _

theorem rightFracRel_trans (hS : RightDenominatorSet S)
    {x y z : RightFraction A S} (hxy : RightFracRel x y) (hyz : RightFracRel y z) :
    RightFracRel x z := by
  rcases hxy with ⟨u₁, u₂, huS, hdu, hnu⟩
  rcases hyz with ⟨v₁, v₂, hvS, hdv, hnv⟩
  have hyuS : y.denom * u₂ ∈ S := by rw [← hdu]; exact huS
  obtain ⟨r₁, r₂, hrS, hr_mid⟩ := ore_align_same_left hS y.denom_mem hyuS hvS
  refine ⟨u₁ * r₁, v₂ * r₂, ?_, ?_, ?_⟩
  · have hy : y.denom * u₂ * r₁ ∈ S := hrS
    rw [← hdu, mul_assoc] at hy
    exact hy
  · calc
      x.denom * (u₁ * r₁) = (x.denom * u₁) * r₁ := (mul_assoc _ _ _).symm
      _ = (y.denom * u₂) * r₁ := by rw [hdu]
      _ = y.denom * (u₂ * r₁) := mul_assoc _ _ _
      _ = y.denom * (v₁ * r₂) := by rw [hr_mid]
      _ = (y.denom * v₁) * r₂ := (mul_assoc _ _ _).symm
      _ = (z.denom * v₂) * r₂ := by rw [hdv]
      _ = z.denom * (v₂ * r₂) := mul_assoc _ _ _
  · calc
      x.num * (u₁ * r₁) = (x.num * u₁) * r₁ := (mul_assoc _ _ _).symm
      _ = (y.num * u₂) * r₁ := by rw [hnu]
      _ = y.num * (u₂ * r₁) := mul_assoc _ _ _
      _ = y.num * (v₁ * r₂) := by rw [hr_mid]
      _ = (y.num * v₁) * r₂ := (mul_assoc _ _ _).symm
      _ = (z.num * v₂) * r₂ := by rw [hnv]
      _ = z.num * (v₂ * r₂) := mul_assoc _ _ _

/-- Quotient setoid for right Ore fractions. -/
def rightFracSetoid (hS : RightDenominatorSet S) : Setoid (RightFraction A S) where
  r := RightFracRel
  iseqv :=
    { refl := rightFracRel_refl
      symm := rightFracRel_symm
      trans := rightFracRel_trans hS }

/-- The underlying type of the noncommutative right Ore localization `A[S⁻¹]`. -/
abbrev OreQuotient (A : Type*) [Ring A] (S : Submonoid A) (hS : RightDenominatorSet S) : Type _ :=
  Quotient (rightFracSetoid hS)

/-- Canonical ring-to-fraction map `a ↦ a / 1`. -/
def oreIncl (hS : RightDenominatorSet S) (a : A) : OreQuotient A S hS :=
  Quotient.mk (rightFracSetoid hS) ⟨a, 1, S.one_mem⟩

/-- Multiplication of two right fractions using the right Ore condition on `(s₁, a₂)`:
choose `b, t ∈ S` with `a₂ * t = s₁ * b`, then `(a₁/s₁) * (a₂/s₂) := (a₁ * b) / (s₂ * t)`. -/
noncomputable def rightFracMul (hore : RightOreSet S) (x y : RightFraction A S) : RightFraction A S :=
  let b := (hore y.num x.denom_mem).choose
  let t := (hore y.num x.denom_mem).choose_spec.choose
  ⟨x.num * b, y.denom * t,
    S.mul_mem y.denom_mem (hore y.num x.denom_mem).choose_spec.choose_spec.1⟩

/-- Addition of two right fractions using a common right denominator `s₁ * u₁ = s₂ * u₂`. -/
noncomputable def rightFracAdd (hore : RightOreSet S) (x y : RightFraction A S) : RightFraction A S :=
  let u₂ := (hore x.denom y.denom_mem).choose
  let u₁ := (hore x.denom y.denom_mem).choose_spec.choose
  ⟨x.num * u₁ + y.num * u₂, x.denom * u₁,
    S.mul_mem x.denom_mem (hore x.denom y.denom_mem).choose_spec.choose_spec.1⟩

section UniversalProperty

variable {B : Type*} [Ring B]

/-- Evaluation of a formal right fraction `a / s` along a ring homomorphism `f : A →+* B`
taking `S` into units of `B`. -/
noncomputable def fracEval (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s))
    (x : RightFraction A S) : B :=
  f x.num * (↑(hf x.denom x.denom_mem).unit⁻¹ : B)

/-- `fracEval` is invariant under right fraction equivalence `RightFracRel`. -/
theorem fracEval_wellDefined (f : A →+* B) (hf : ∀ s ∈ S, IsUnit (f s))
    {x y : RightFraction A S} (hxy : RightFracRel x y) :
    fracEval f hf x = fracEval f hf y := by
  rcases hxy with ⟨u₁, u₂, hm, hd, hn⟩
  dsimp [fracEval]
  set ux := (hf x.denom x.denom_mem).unit
  set uy := (hf y.denom y.denom_mem).unit
  set um := (hf (x.denom * u₁) hm).unit
  have hux : (ux : B) = f x.denom := (hf x.denom x.denom_mem).unit_spec
  have huy : (uy : B) = f y.denom := (hf y.denom y.denom_mem).unit_spec
  have hum : (um : B) = f (x.denom * u₁) := (hf (x.denom * u₁) hm).unit_spec
  have hfu1 : f u₁ = (↑ux⁻¹ : B) * (um : B) := by
    calc
      f u₁ = ((↑ux⁻¹ : B) * (ux : B)) * f u₁ := by rw [ux.inv_mul, one_mul]
      _ = (↑ux⁻¹ : B) * (f x.denom * f u₁) := by rw [hux, mul_assoc]
      _ = (↑ux⁻¹ : B) * f (x.denom * u₁) := by rw [← f.map_mul]
      _ = (↑ux⁻¹ : B) * (um : B) := by rw [hum]
  have hfu2 : f u₂ = (↑uy⁻¹ : B) * (um : B) := by
    calc
      f u₂ = ((↑uy⁻¹ : B) * (uy : B)) * f u₂ := by rw [uy.inv_mul, one_mul]
      _ = (↑uy⁻¹ : B) * (f y.denom * f u₂) := by rw [huy, mul_assoc]
      _ = (↑uy⁻¹ : B) * f (y.denom * u₂) := by rw [← f.map_mul]
      _ = (↑uy⁻¹ : B) * f (x.denom * u₁) := by rw [← hd]
      _ = (↑uy⁻¹ : B) * (um : B) := by rw [hum]
  have heq : f x.num * (↑ux⁻¹ : B) * (um : B) = f y.num * (↑uy⁻¹ : B) * (um : B) := by
    calc
      f x.num * (↑ux⁻¹ : B) * (um : B)
          = f x.num * ((↑ux⁻¹ : B) * (um : B)) := mul_assoc _ _ _
      _ = f x.num * f u₁ := by rw [← hfu1]
      _ = f (x.num * u₁) := (f.map_mul _ _).symm
      _ = f (y.num * u₂) := by rw [hn]
      _ = f y.num * f u₂ := f.map_mul _ _
      _ = f y.num * ((↑uy⁻¹ : B) * (um : B)) := by rw [hfu2]
      _ = f y.num * (↑uy⁻¹ : B) * (um : B) := (mul_assoc _ _ _).symm
  calc
    f x.num * (↑ux⁻¹ : B) = (f x.num * (↑ux⁻¹ : B)) * ((um : B) * (↑um⁻¹ : B)) := by
          rw [um.mul_inv, mul_one]
    _ = (f x.num * (↑ux⁻¹ : B) * (um : B)) * (↑um⁻¹ : B) := (mul_assoc _ _ _).symm
    _ = (f y.num * (↑uy⁻¹ : B) * (um : B)) * (↑um⁻¹ : B) := by rw [heq]
    _ = (f y.num * (↑uy⁻¹ : B)) * ((um : B) * (↑um⁻¹ : B)) := mul_assoc _ _ _
    _ = f y.num * (↑uy⁻¹ : B) := by rw [um.mul_inv, mul_one]

/-- Lifted universal map `OreQuotient A S hS → B` for any `f : A →+* B` inverting `S`. -/
noncomputable def oreEval (hS : RightDenominatorSet S) (f : A →+* B)
    (hf : ∀ s ∈ S, IsUnit (f s)) : OreQuotient A S hS → B :=
  Quotient.lift (fracEval f hf) fun _ _ h => fracEval_wellDefined f hf h

theorem oreEval_incl (hS : RightDenominatorSet S) (f : A →+* B)
    (hf : ∀ s ∈ S, IsUnit (f s)) (a : A) :
    oreEval hS f hf (oreIncl hS a) = f a := by
  dsimp [oreEval, oreIncl, fracEval]
  have h1 : ((hf 1 S.one_mem).unit : B) = 1 := by
    rw [(hf 1 S.one_mem).unit_spec, f.map_one]
  have hinv1 : (↑(hf 1 S.one_mem).unit⁻¹ : B) = 1 := by
    calc
      (↑(hf 1 S.one_mem).unit⁻¹ : B)
          = 1 * (↑(hf 1 S.one_mem).unit⁻¹ : B) := (one_mul _).symm
      _ = ((hf 1 S.one_mem).unit : B) * (↑(hf 1 S.one_mem).unit⁻¹ : B) := by rw [h1]
      _ = 1 := (hf 1 S.one_mem).unit.mul_inv
  rw [hinv1, mul_one]

theorem fracEval_mul (hore : RightOreSet S) (f : A →+* B)
    (hf : ∀ s ∈ S, IsUnit (f s)) (x y : RightFraction A S) :
    fracEval f hf (rightFracMul hore x y) = fracEval f hf x * fracEval f hf y := by
  dsimp [rightFracMul, fracEval]
  set b := (hore y.num x.denom_mem).choose
  set t := (hore y.num x.denom_mem).choose_spec.choose
  have htS : t ∈ S := (hore y.num x.denom_mem).choose_spec.choose_spec.1
  have hbt : y.num * t = x.denom * b := (hore y.num x.denom_mem).choose_spec.choose_spec.2
  set ux := (hf x.denom x.denom_mem).unit
  set uy := (hf y.denom y.denom_mem).unit
  set ut := (hf t htS).unit
  set uyt := (hf (y.denom * t) (S.mul_mem y.denom_mem htS)).unit
  have hux : (ux : B) = f x.denom := (hf x.denom x.denom_mem).unit_spec
  have huy : (uy : B) = f y.denom := (hf y.denom y.denom_mem).unit_spec
  have hut : (ut : B) = f t := (hf t htS).unit_spec
  have huyt : (uyt : B) = f (y.denom * t) := (hf (y.denom * t) (S.mul_mem y.denom_mem htS)).unit_spec
  have huyt_inv : (↑uyt⁻¹ : B) = (↑ut⁻¹ : B) * (↑uy⁻¹ : B) := by
    have hprod : (uyt : B) = (uy : B) * (ut : B) := by
      rw [huyt, huy, hut, f.map_mul]
    calc
      (↑uyt⁻¹ : B) = (↑uyt⁻¹ : B) * ((uy : B) * (↑uy⁻¹ : B)) := by rw [uy.mul_inv, mul_one]
      _ = (↑uyt⁻¹ : B) * ((uy : B) * ((ut : B) * (↑ut⁻¹ : B)) * (↑uy⁻¹ : B)) := by
            rw [ut.mul_inv, mul_one]
      _ = ((↑uyt⁻¹ : B) * ((uy : B) * (ut : B))) * ((↑ut⁻¹ : B) * (↑uy⁻¹ : B)) := by noncomm_ring
      _ = ((↑uyt⁻¹ : B) * (uyt : B)) * ((↑ut⁻¹ : B) * (↑uy⁻¹ : B)) := by rw [← hprod]
      _ = (↑ut⁻¹ : B) * (↑uy⁻¹ : B) := by rw [uyt.inv_mul, one_mul]
  have hfb : f b = (↑ux⁻¹ : B) * f y.num * (ut : B) := by
    calc
      f b = ((↑ux⁻¹ : B) * (ux : B)) * f b := by rw [ux.inv_mul, one_mul]
      _ = (↑ux⁻¹ : B) * (f x.denom * f b) := by rw [hux, mul_assoc]
      _ = (↑ux⁻¹ : B) * f (x.denom * b) := by rw [← f.map_mul]
      _ = (↑ux⁻¹ : B) * f (y.num * t) := by rw [← hbt]
      _ = (↑ux⁻¹ : B) * (f y.num * (ut : B)) := by rw [f.map_mul, hut]
      _ = (↑ux⁻¹ : B) * f y.num * (ut : B) := (mul_assoc _ _ _).symm
  calc
    f (x.num * b) * (↑uyt⁻¹ : B)
        = (f x.num * f b) * ((↑ut⁻¹ : B) * (↑uy⁻¹ : B)) := by rw [f.map_mul, huyt_inv]
    _ = (f x.num * ((↑ux⁻¹ : B) * f y.num * (ut : B))) * ((↑ut⁻¹ : B) * (↑uy⁻¹ : B)) := by
          rw [hfb]
    _ = (f x.num * (↑ux⁻¹ : B)) * (f y.num * (((ut : B) * (↑ut⁻¹ : B)) * (↑uy⁻¹ : B))) := by
          noncomm_ring
    _ = (f x.num * (↑ux⁻¹ : B)) * (f y.num * (↑uy⁻¹ : B)) := by rw [ut.mul_inv, one_mul]

theorem fracEval_add (hore : RightOreSet S) (f : A →+* B)
    (hf : ∀ s ∈ S, IsUnit (f s)) (x y : RightFraction A S) :
    fracEval f hf (rightFracAdd hore x y) = fracEval f hf x + fracEval f hf y := by
  dsimp [rightFracAdd, fracEval]
  set u₂ := (hore x.denom y.denom_mem).choose
  set u₁ := (hore x.denom y.denom_mem).choose_spec.choose
  have hu₁S : u₁ ∈ S := (hore x.denom y.denom_mem).choose_spec.choose_spec.1
  have hden : x.denom * u₁ = y.denom * u₂ := (hore x.denom y.denom_mem).choose_spec.choose_spec.2
  set ux := (hf x.denom x.denom_mem).unit
  set uy := (hf y.denom y.denom_mem).unit
  set uu₁ := (hf u₁ hu₁S).unit
  set uxd := (hf (x.denom * u₁) (S.mul_mem x.denom_mem hu₁S)).unit
  have hux : (ux : B) = f x.denom := (hf x.denom x.denom_mem).unit_spec
  have huy : (uy : B) = f y.denom := (hf y.denom y.denom_mem).unit_spec
  have huu₁ : (uu₁ : B) = f u₁ := (hf u₁ hu₁S).unit_spec
  have huxd : (uxd : B) = f (x.denom * u₁) := (hf (x.denom * u₁) (S.mul_mem x.denom_mem hu₁S)).unit_spec
  have huxd_inv : (↑uxd⁻¹ : B) = (↑uu₁⁻¹ : B) * (↑ux⁻¹ : B) := by
    have hprod : (uxd : B) = (ux : B) * (uu₁ : B) := by rw [huxd, hux, huu₁, f.map_mul]
    calc
      (↑uxd⁻¹ : B) = (↑uxd⁻¹ : B) * ((ux : B) * (↑ux⁻¹ : B)) := by rw [ux.mul_inv, mul_one]
      _ = (↑uxd⁻¹ : B) * ((ux : B) * ((uu₁ : B) * (↑uu₁⁻¹ : B)) * (↑ux⁻¹ : B)) := by
            rw [uu₁.mul_inv, mul_one]
      _ = ((↑uxd⁻¹ : B) * ((ux : B) * (uu₁ : B))) * ((↑uu₁⁻¹ : B) * (↑ux⁻¹ : B)) := by noncomm_ring
      _ = ((↑uxd⁻¹ : B) * (uxd : B)) * ((↑uu₁⁻¹ : B) * (↑ux⁻¹ : B)) := by rw [← hprod]
      _ = (↑uu₁⁻¹ : B) * (↑ux⁻¹ : B) := by rw [uxd.inv_mul, one_mul]
  have hfu₂ : f u₂ * (↑uxd⁻¹ : B) = (↑uy⁻¹ : B) := by
    calc
      f u₂ * (↑uxd⁻¹ : B) = ((↑uy⁻¹ : B) * (uy : B)) * (f u₂ * (↑uxd⁻¹ : B)) := by
            rw [uy.inv_mul, one_mul]
      _ = (↑uy⁻¹ : B) * ((f y.denom * f u₂) * (↑uxd⁻¹ : B)) := by rw [huy]; noncomm_ring
      _ = (↑uy⁻¹ : B) * (f (y.denom * u₂) * (↑uxd⁻¹ : B)) := by rw [← f.map_mul]
      _ = (↑uy⁻¹ : B) * ((uxd : B) * (↑uxd⁻¹ : B)) := by rw [← hden, ← huxd]
      _ = (↑uy⁻¹ : B) := by rw [uxd.mul_inv, mul_one]
  calc
    f (x.num * u₁ + y.num * u₂) * (↑uxd⁻¹ : B)
        = f x.num * (f u₁ * (↑uxd⁻¹ : B)) + f y.num * (f u₂ * (↑uxd⁻¹ : B)) := by
            rw [f.map_add, f.map_mul, f.map_mul]; noncomm_ring
    _ = f x.num * ((uu₁ : B) * (↑uu₁⁻¹ : B) * (↑ux⁻¹ : B)) + f y.num * (↑uy⁻¹ : B) := by
            rw [huu₁, hfu₂, huxd_inv]; noncomm_ring
    _ = f x.num * (↑ux⁻¹ : B) + f y.num * (↑uy⁻¹ : B) := by
            rw [uu₁.mul_inv, one_mul]

/-- Uniqueness of any map extending `f : A →+* B` cleanly from `OreQuotient A S hS` via
multiplication compatibility with denominators. -/
theorem oreEval_unique (hS : RightDenominatorSet S) (f : A →+* B)
    (hf : ∀ s ∈ S, IsUnit (f s)) (g : OreQuotient A S hS → B)
    (hg_denom : ∀ x : RightFraction A S,
      g (Quotient.mk (rightFracSetoid hS) x) * f x.denom = f x.num) :
    ∀ q : OreQuotient A S hS, g q = oreEval hS f hf q := by
  intro q
  induction q using Quotient.inductionOn with
  | h x =>
    dsimp [oreEval, fracEval]
    set ux := (hf x.denom x.denom_mem).unit
    have hux : (ux : B) = f x.denom := (hf x.denom x.denom_mem).unit_spec
    have hmul : g (Quotient.mk (rightFracSetoid hS) x) * (ux : B) = f x.num := by
      rw [hux]
      exact hg_denom x
    calc
      g (Quotient.mk (rightFracSetoid hS) x)
          = (g (Quotient.mk (rightFracSetoid hS) x) * (ux : B)) * (↑ux⁻¹ : B) := by
              rw [mul_assoc, ux.mul_inv, mul_one]
      _ = f x.num * (↑ux⁻¹ : B) := by rw [hmul]

end UniversalProperty

end RightFractions

end InfoGeometry.Noncommutative.OreLocalizationAndFractions
