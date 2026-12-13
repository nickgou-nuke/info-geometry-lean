/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/- SPDX-License-Identifier: Apache-2.0 -/

import Mathlib
set_option autoImplicit false

/-!
# Conjugation and norm on the archimedean coefficient groups
-/

namespace InfoGeometry.Arithmetic.LocalWeilReal

/-- The abelianization of a direct product is the product of the
abelianizations. The two inclusions commute after passage to the
abelianization, which makes the componentwise inverse multiplicative. -/
def abelianizationProdEquiv (G H : Type*) [Group G] [Group H] :
    Group.Abelianization (G × H) ≃* Group.Abelianization G × Group.Abelianization H := by
  let toF : Group.Abelianization (G × H) →* Group.Abelianization G × Group.Abelianization H :=
    Group.Abelianization.lift
      ((Group.Abelianization.of.comp (MonoidHom.fst G H)).prod
        (Group.Abelianization.of.comp (MonoidHom.snd G H)))
  let fL : Group.Abelianization G →* Group.Abelianization (G × H) :=
    Group.Abelianization.lift (Group.Abelianization.of.comp (MonoidHom.inl G H))
  let fR : Group.Abelianization H →* Group.Abelianization (G × H) :=
    Group.Abelianization.lift (Group.Abelianization.of.comp (MonoidHom.inr G H))
  let invF : Group.Abelianization G × Group.Abelianization H →* Group.Abelianization (G × H) :=
    { toFun := fun p => fL p.1 * fR p.2
      map_one' := by simp [fL, fR]
      map_mul' := by
        intro p q
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        ac_rfl }
  refine
    { toFun := toF
      invFun := invF
      left_inv := ?_
      right_inv := ?_
      map_mul' := toF.map_mul }
  · intro x
    refine QuotientGroup.induction_on x ?_
    rintro ⟨g, h⟩
    change Group.Abelianization.of (g, 1) * Group.Abelianization.of (1, h) =
      Group.Abelianization.of (g, h)
    calc
      Group.Abelianization.of (g, 1) * Group.Abelianization.of (1, h) =
          Group.Abelianization.of ((g, 1) * (1, h)) := (map_mul _ _ _).symm
      _ = Group.Abelianization.of (g, h) := by congr 1; ext <;> simp
  · rintro ⟨a, b⟩
    refine QuotientGroup.induction_on a ?_
    intro g
    refine QuotientGroup.induction_on b ?_
    intro h
    change toF (fL (Group.Abelianization.of g) * fR (Group.Abelianization.of h)) =
      (Group.Abelianization.of g, Group.Abelianization.of h)
    rw [map_mul]
    simp [toF, fL, fR]

/-- Complex conjugation on the multiplicative group of nonzero complex numbers. -/
def conjugateUnit : ℂˣ →* ℂˣ where
  toFun z := Units.map (starRingEnd ℂ).toMonoidHom z
  map_one' := by ext; simp
  map_mul' z w := by ext; simp

@[simp] theorem conjugateUnit_val (z : ℂˣ) :
    ((conjugateUnit z : ℂˣ) : ℂ) = starRingEnd ℂ (z : ℂ) := rfl

@[simp] theorem conjugateUnit_involutive (z : ℂˣ) :
    conjugateUnit (conjugateUnit z) = z := by
  ext
  exact Complex.conj_conj (z : ℂ)

/-- The norm-square of the conjugation commutator is one. -/
theorem conjugation_commutator_normSq (z : ℂˣ) :
    Complex.normSq ((conjugateUnit z * z⁻¹ : ℂˣ) : ℂ) = 1 := by
  simp only [Units.val_mul, conjugateUnit_val, map_mul, Complex.normSq_conj]
  have hz : Complex.normSq (z : ℂ) ≠ 0 := by
    exact ne_of_gt (Complex.normSq_pos.mpr z.ne_zero)
  have hinv : Complex.normSq ((z⁻¹ : ℂˣ) : ℂ) =
      (Complex.normSq (z : ℂ))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Complex.normSq_inv]
  rw [hinv, mul_inv_cancel₀ hz]

/-- Squared complex modulus as a multiplicative homomorphism to nonzero reals. -/
noncomputable def normSqUnit : ℂˣ →* ℝˣ where
  toFun z := Units.mk0 (Complex.normSq (z : ℂ))
    (ne_of_gt (Complex.normSq_pos.mpr z.ne_zero))
  map_one' := by ext; simp
  map_mul' z w := by
    ext
    simp [Complex.normSq_mul]

@[simp] theorem normSqUnit_value (z : ℂˣ) :
    ((normSqUnit z : ℝˣ) : ℝ) = Complex.normSq (z : ℂ) := rfl

theorem normSqUnit_positive (z : ℂˣ) :
    0 < ((normSqUnit z : ℝˣ) : ℝ) :=
  Complex.normSq_pos.mpr z.ne_zero

/-- Every norm-one complex unit is a conjugation commutator. -/
theorem hilbert90_circle (u : ℂˣ) (hu : Complex.normSq (u : ℂ) = 1) :
    ∃ z : ℂˣ, conjugateUnit z * z⁻¹ = u := by
  by_cases h : (u : ℂ) = -1
  · refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_⟩
    apply Units.ext
    change starRingEnd ℂ Complex.I * Complex.I⁻¹ = (u : ℂ)
    rw [h]
    norm_num
  · have hmul : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
      rw [Complex.mul_conj, hu]
      norm_num
    have hw : 1 + starRingEnd ℂ (u : ℂ) ≠ 0 := by
      intro hz
      have hzc := congrArg (starRingEnd ℂ) hz
      simp only [map_add, map_one, Complex.conj_conj, map_zero] at hzc
      have hu_neg : (u : ℂ) = -1 := eq_neg_of_add_eq_zero_right hzc
      exact h hu_neg
    let z : ℂˣ := Units.mk0 (1 + starRingEnd ℂ (u : ℂ)) hw
    refine ⟨z, ?_⟩
    apply Units.ext
    change starRingEnd ℂ (1 + starRingEnd ℂ (u : ℂ)) *
      (1 + starRingEnd ℂ (u : ℂ))⁻¹ = (u : ℂ)
    have hnum : starRingEnd ℂ (1 + starRingEnd ℂ (u : ℂ)) =
        (u : ℂ) * (1 + starRingEnd ℂ (u : ℂ)) := by
      simp only [map_add, map_one, Complex.conj_conj]
      calc
        1 + (u : ℂ) = (u : ℂ) * starRingEnd ℂ (u : ℂ) + (u : ℂ) := by rw [hmul]
        _ = (u : ℂ) * (1 + starRingEnd ℂ (u : ℂ)) := by ring
    rw [hnum, mul_assoc, mul_inv_cancel₀ hw]
    simp

/-! ### The two-component real Weil group

The multiplication records the conjugation action on `ℂˣ` and the square of
the lift of complex conjugation. -/

/-- The sign `ε` viewed as a complex unit. -/
def signToComplex (ε : ℤˣ) : ℂˣ :=
  Units.map (Int.castRingHom ℂ).toMonoidHom ε

/-- The sign `ε` viewed as a real unit. -/
def signToReal (ε : ℤˣ) : ℝˣ :=
  Units.map (Int.castRingHom ℝ).toMonoidHom ε

theorem signToComplex_sq (ε : ℤˣ) : signToComplex ε * signToComplex ε = 1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [signToComplex, h]

theorem signToReal_sq (ε : ℤˣ) : signToReal ε * signToReal ε = 1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [signToReal, h]

@[simp] theorem conjugateUnit_signToComplex (ε : ℤˣ) :
    conjugateUnit (signToComplex ε) = signToComplex ε := by
  rcases Int.units_eq_one_or ε with h | h <;> subst ε <;> ext <;> simp [signToComplex]

/-- The real Weil group with the selected square of its conjugation lift. -/
def WeilReal (_ε : ℤˣ) : Type := Bool × ℂˣ

namespace WeilReal

def isJ {ε : ℤˣ} (g : WeilReal ε) : Bool := g.1
def val {ε : ℤˣ} (g : WeilReal ε) : ℂˣ := g.2
def mk {ε : ℤˣ} (isJ : Bool) (val : ℂˣ) : WeilReal ε := (isJ, val)
@[ext] theorem ext {ε : ℤˣ} {g h : WeilReal ε} (hj : g.isJ = h.isJ) (hv : g.val = h.val) :
    g = h :=
  Prod.ext hj hv

def mul {ε : ℤˣ} (x y : WeilReal ε) : WeilReal ε :=
  match x.1, y.1 with
  | false, false => ⟨false, x.2 * y.2⟩
  | false, true => ⟨true, conjugateUnit x.2 * y.2⟩
  | true, false => ⟨true, x.2 * y.2⟩
  | true, true => ⟨false, signToComplex ε * conjugateUnit x.2 * y.2⟩

def one (ε : ℤˣ) : WeilReal ε := ⟨false, 1⟩

def inv {ε : ℤˣ} (x : WeilReal ε) : WeilReal ε :=
  match x.1 with
  | false => ⟨false, x.2⁻¹⟩
  | true => ⟨true, signToComplex ε * (conjugateUnit x.2)⁻¹⟩

private theorem mul_assoc' {ε : ℤˣ} (x y z : WeilReal ε) :
    mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases z with ⟨c, w⟩
  cases a <;> cases b <;> cases c <;>
    apply WeilReal.ext <;>
    simp [mul, isJ, val, map_mul, conjugateUnit_involutive, conjugateUnit_signToComplex] <;>
    ac_rfl

instance instGroup (ε : ℤˣ) : Group (WeilReal ε) where
  mul := fun x y => WeilReal.mul x y
  one := one ε
  inv := inv
  mul_assoc := mul_assoc'
  one_mul := by
    intro x
    change mul (one ε) x = x
    rcases x with ⟨b, z⟩
    cases b with
    | false => apply WeilReal.ext <;> simp [mul, one, isJ, val]
    | true => apply WeilReal.ext <;> simp [mul, one, isJ, val]
  mul_one := by
    intro x
    change mul x (one ε) = x
    rcases x with ⟨b, z⟩
    cases b with
    | false => apply WeilReal.ext <;> simp [mul, one, isJ, val]
    | true => apply WeilReal.ext <;> simp [mul, one, isJ, val]
  inv_mul_cancel := by
    intro x
    change mul (inv x) x = one ε
    rcases x with ⟨b, z⟩
    cases b with
    | false =>
      apply WeilReal.ext
      · rfl
      · apply Units.ext
        simp [mul, inv, one, val]
    | true =>
      apply WeilReal.ext
      · rfl
      · apply Units.ext
        simp [mul, inv, one, val, map_mul, conjugateUnit_signToComplex,
          conjugateUnit_involutive, signToComplex_sq, mul_left_comm, mul_comm]

/-- The lift of complex conjugation. -/
def j (ε : ℤˣ) : WeilReal ε := ⟨true, 1⟩

/-- Inclusion of the complex component. -/
def inclC (ε : ℤˣ) : ℂˣ →* WeilReal ε where
  toFun z := ⟨false, z⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Quotient map recording the two cosets of the real Weil group. -/
def proj (ε : ℤˣ) : WeilReal ε →* ℤˣ where
  toFun g := if g.isJ then -1 else 1
  map_one' := rfl
  map_mul' := by
    rintro ⟨b, z⟩ ⟨c, w⟩
    change (if (WeilReal.mul ⟨b, z⟩ ⟨c, w⟩).isJ then -1 else 1) =
      (if b then -1 else 1) * (if c then -1 else 1)
    cases b <;> cases c <;> simp [WeilReal.mul, WeilReal.isJ]

@[simp] theorem proj_apply (ε : ℤˣ) (g : WeilReal ε) :
    proj ε g = if g.isJ then -1 else 1 := rfl

@[simp] theorem inclC_apply (ε : ℤˣ) (z : ℂˣ) :
    inclC ε z = ⟨false, z⟩ := rfl

@[simp] theorem proj_j (ε : ℤˣ) : proj ε (j ε) = -1 := by
  change (if true then -1 else 1) = -1
  rfl

/-- The complex component is the kernel of the quotient map, and the quotient
map is surjective. -/
theorem exact_sequence (ε : ℤˣ) :
    Function.Injective (inclC ε) ∧ Function.Surjective (proj ε) ∧
      ∀ g, g ∈ (proj ε).ker ↔ g ∈ (inclC ε).range := by
  refine ⟨?_, ?_, ?_⟩
  · intro z w h
    exact congrArg WeilReal.val h
  · intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨j ε, rfl⟩
  · intro g
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    rcases g with ⟨b, z⟩
    cases b
    · change (1 : ℤˣ) = 1 ↔ ∃ x : ℂˣ, (inclC ε x : WeilReal ε) = ⟨false, z⟩
      exact ⟨fun _ => ⟨z, rfl⟩, fun _ => rfl⟩
    · change (-1 : ℤˣ) = 1 ↔ ∃ x : ℂˣ, (inclC ε x : WeilReal ε) = ⟨true, z⟩
      constructor
      · intro h
        exact absurd h (by decide)
      · rintro ⟨x, hx⟩
        have hjb := congrArg isJ hx
        change false = true at hjb
        cases hjb

/-- A section of the positive-cocycle quotient map. -/
def splitSection : ℤˣ →* WeilReal 1 where
  toFun u := if u = 1 then 1 else j 1
  map_one' := by simp
  map_mul' u v := by
    have hne : (1 : ℤˣ) ≠ (-1 : ℤˣ) := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp only [hne.symm, ↓reduceIte, one_mul]
    · simp only [hne.symm, ↓reduceIte, mul_one]
    · simp only [hne.symm, ↓reduceIte]
      change (⟨false, 1⟩ : WeilReal 1) = WeilReal.mul ⟨true, 1⟩ ⟨true, 1⟩
      apply WeilReal.ext
      · rfl
      · apply Units.ext
        simp [WeilReal.mul, signToComplex]

/-- The positive-cocycle extension is split by `splitSection`. -/
theorem positive_extension_splits :
    ∀ u : ℤˣ, proj 1 (splitSection u) = u := by
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · norm_num [splitSection, proj, one]
  · change proj 1 (j 1) = -1
    exact proj_j 1

/-- The negative-cocycle extension has no homomorphic section of `proj`. -/
theorem negative_extension_nonsplit :
    ¬ ∃ s : ℤˣ →* WeilReal (-1), ∀ u, proj (-1) (s u) = u := by
  rintro ⟨s, hs⟩
  have hsq : s (-1) * s (-1) = 1 := by
    rw [← map_mul]
    simp
  rcases h : s (-1) with ⟨b, z⟩
  rw [h] at hsq
  have hproj := hs (-1)
  rw [h] at hproj
  cases b
  · change (if false then (-1 : ℤˣ) else 1) = -1 at hproj
    norm_num at hproj
  · have hunit : signToComplex (-1) * conjugateUnit z * z = 1 := by
      change WeilReal.mul (⟨true, z⟩ : WeilReal (-1)) ⟨true, z⟩ =
        ⟨false, 1⟩ at hsq
      change (⟨false, signToComplex (-1) * conjugateUnit z * z⟩ : WeilReal (-1)) =
        ⟨false, 1⟩ at hsq
      exact congrArg (fun a : WeilReal (-1) => WeilReal.val a) hsq
    have hval :
        ((signToComplex (-1) * conjugateUnit z * z : ℂˣ) : ℂ) = 1 :=
      congrArg (fun a : ℂˣ => (a : ℂ)) hunit
    have hsign : signToComplex (-1) = -1 := by
      apply Units.ext
      simp [signToComplex]
    rw [hsign] at hval
    change (-1 : ℂ) * starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 at hval
    have hcz : starRingEnd ℂ (z : ℂ) * (z : ℂ) =
        (Complex.normSq (z : ℂ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hval' : -((starRingEnd ℂ (z : ℂ)) * (z : ℂ)) = 1 := by
      simpa [mul_assoc] using hval
    have hnorm : -((Complex.normSq (z : ℂ) : ℂ)) = 1 := by
      rw [← hcz]
      exact hval'
    have hre := congrArg Complex.re hnorm
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
    have hpos : 0 < Complex.normSq (z : ℂ) :=
      Complex.normSq_pos.mpr z.ne_zero
    linarith

theorem j_sq (ε : ℤˣ) :
    j ε * j ε = inclC ε (signToComplex ε) := by
  change WeilReal.mul (j ε) (j ε) = inclC ε (signToComplex ε)
  apply WeilReal.ext
  · rfl
  · apply Units.ext
    change ((signToComplex ε * conjugateUnit 1 * 1 : ℂˣ) : ℂ) =
      ((signToComplex ε : ℂˣ) : ℂ)
    simp

theorem j_conj (ε : ℤˣ) (z : ℂˣ) :
    j ε * inclC ε z * (j ε)⁻¹ = inclC ε (conjugateUnit z) := by
  apply WeilReal.ext
  · rfl
  · apply Units.ext
    change ((signToComplex ε * conjugateUnit (1 * z) *
      (signToComplex ε * (conjugateUnit 1)⁻¹) : ℂˣ) : ℂ) = _
    simp only [one_mul, map_one, inv_one, mul_one]
    calc
      ((signToComplex ε * conjugateUnit z * signToComplex ε : ℂˣ) : ℂ) =
          (((signToComplex ε * signToComplex ε) * conjugateUnit z : ℂˣ) : ℂ) := by
            congr 1
            ac_rfl
      _ = ((conjugateUnit z : ℂˣ) : ℂ) := by
            rw [signToComplex_sq]
            simp

/-- The commutator of the conjugation lift with `z` is `conj(z) / z`. -/
theorem j_commutator (ε : ℤˣ) (z : ℂˣ) :
    j ε * inclC ε z * (j ε)⁻¹ * (inclC ε z)⁻¹ =
      inclC ε (conjugateUnit z * z⁻¹) := by
  rw [j_conj]
  rfl

private theorem signToComplex_normSq (ε : ℤˣ) :
    Complex.normSq ((signToComplex ε : ℂˣ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or ε with h | h <;> simp [signToComplex, h]

/-- Transfer from the real Weil group to the nonzero reals. -/
noncomputable def Ver (ε : ℤˣ) : WeilReal ε →* ℝˣ where
  toFun
    | ⟨false, z⟩ => normSqUnit z
    | ⟨true, z⟩ => signToReal ε * normSqUnit z
  map_one' := by
    change normSqUnit 1 = 1
    exact normSqUnit.map_one
  map_mul' := by
    rintro ⟨b, z⟩ ⟨c, w⟩
    cases b <;> cases c
    · change normSqUnit (z * w) = normSqUnit z * normSqUnit w
      exact (normSqUnit).map_mul z w
    · change signToReal ε * normSqUnit (conjugateUnit z * w) =
        normSqUnit z * (signToReal ε * normSqUnit w)
      rw [map_mul]
      have hconj : normSqUnit (conjugateUnit z) = normSqUnit z := by
        apply Units.ext
        simp [normSqUnit, Complex.normSq_conj]
      rw [hconj]
      ac_rfl
    · change signToReal ε * normSqUnit (z * w) =
        (signToReal ε * normSqUnit z) * normSqUnit w
      rw [map_mul]
      ac_rfl
    · change normSqUnit (signToComplex ε * conjugateUnit z * w) =
        (signToReal ε * normSqUnit z) * (signToReal ε * normSqUnit w)
      rw [map_mul, map_mul]
      have hε : normSqUnit (signToComplex ε) = 1 := by
        apply Units.ext
        exact signToComplex_normSq ε
      have hconj : normSqUnit (conjugateUnit z) = normSqUnit z := by
        apply Units.ext
        simp [normSqUnit, Complex.normSq_conj]
      rw [hε, hconj]
      calc
        1 * normSqUnit z * normSqUnit w =
            (signToReal ε * signToReal ε) * (normSqUnit z * normSqUnit w) := by
              rw [signToReal_sq ε]
              simp
        _ = (signToReal ε * normSqUnit z) * (signToReal ε * normSqUnit w) := by
              ac_rfl

/-- Transfer on the conjugation coset has the selected sign and squared norm. -/
theorem Ver_value (ε : ℤˣ) (g : WeilReal ε) :
    ((Ver ε g : ℝˣ) : ℝ) =
      (if g.isJ then ((signToReal ε : ℝˣ) : ℝ) else 1) *
        Complex.normSq (g.val : ℂ) := by
  rcases g with ⟨b, z⟩
  cases b <;> simp [Ver, normSqUnit, isJ, val]

/-- The `j² = -1` transfer reaches every nonzero real number. -/
theorem Ver_weil_surjective : Function.Surjective (Ver (-1)) := by
  intro x
  rcases lt_or_gt_of_ne x.ne_zero with hx | hx
  · have hpos : 0 < -(x : ℝ) := neg_pos.mpr hx
    have hsqrt_ne : Real.sqrt (-(x : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    let z : ℂˣ := Units.mk0 (Real.sqrt (-(x : ℝ)) : ℂ)
      (Complex.ofReal_ne_zero.mpr hsqrt_ne)
    refine ⟨⟨true, z⟩, ?_⟩
    apply Units.ext
    simp [Ver, signToReal, normSqUnit, z, Real.mul_self_sqrt (le_of_lt hpos)]
  · have hsqrt_ne : Real.sqrt (x : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    let z : ℂˣ := Units.mk0 (Real.sqrt (x : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr hsqrt_ne)
    refine ⟨⟨false, z⟩, ?_⟩
    apply Units.ext
    simp [Ver, normSqUnit, z, Real.mul_self_sqrt (le_of_lt hx)]

/-- Transfer-kernel elements have the identity component and unit norm. -/
theorem Ver_weil_ker_iff (g : WeilReal (-1)) :
    g ∈ (Ver (-1)).ker ↔ g.isJ = false ∧ Complex.normSq (g.val : ℂ) = 1 := by
  rcases g with ⟨b, z⟩
  cases b with
  | false =>
    constructor
    · intro hg
      have hv := congrArg Units.val hg
      change ((normSqUnit z : ℝˣ) : ℝ) = 1 at hv
      simpa [normSqUnit_value, isJ, val] using hv
    · intro h
      apply Units.ext
      change Complex.normSq (z : ℂ) = 1
      exact h.2
  | true =>
    constructor
    · intro hg
      have hval := Ver_value (-1) ⟨true, z⟩
      have h1 : ((Ver (-1) ⟨true, z⟩ : ℝˣ) : ℝ) = 1 := by
        simpa using congrArg (fun u : ℝˣ => (u : ℝ)) hg
      rw [h1] at hval
      have hsign : ((signToReal (-1) : ℝˣ) : ℝ) = -1 := by
        norm_num [signToReal]
      rw [hsign] at hval
      have hpos : 0 < Complex.normSq (z : ℂ) :=
        Complex.normSq_pos.mpr z.ne_zero
      simp only [isJ, val, ite_true] at hval
      linarith
    · rintro ⟨hfalse, _⟩
      cases hfalse

/-- Every transfer-kernel element becomes the identity in the abelianization. -/
theorem ab_of_eq_one_of_mem_ker (g : WeilReal (-1))
    (hg : g ∈ (Ver (-1)).ker) : Group.Abelianization.of g = 1 := by
  rcases (Ver_weil_ker_iff g).mp hg with ⟨hJ, hnorm⟩
  obtain ⟨z, hz⟩ := hilbert90_circle g.val hnorm
  have hg_eq : g = inclC (-1) g.val := by
    rcases g with ⟨b, v⟩
    cases b with
    | false => rfl
    | true => exact (Bool.noConfusion hJ)
  calc
    Group.Abelianization.of g = Group.Abelianization.of (inclC (-1) g.val) :=
      congrArg Group.Abelianization.of hg_eq
    _ = Group.Abelianization.of
          (j (-1) * inclC (-1) z * (j (-1))⁻¹ * (inclC (-1) z)⁻¹) := by
        rw [j_commutator, hz]
    _ = 1 := by
      simp only [map_mul, map_inv]
      simp [mul_assoc]

/-- The transfer induced on the abelianization is injective. -/
theorem lift_Ver_weil_injective :
    Function.Injective (Group.Abelianization.lift (Ver (-1))) := by
  intro x y hxy
  have h1 : Group.Abelianization.lift (Ver (-1)) (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have h2 : x * y⁻¹ = 1 := by
    refine QuotientGroup.induction_on (x * y⁻¹) ?_ h1
    intro g hg
    change Group.Abelianization.of g = 1
    change Ver (-1) g = 1 at hg
    have hker : g ∈ (Ver (-1)).ker := by
      rw [MonoidHom.mem_ker]
      exact hg
    exact ab_of_eq_one_of_mem_ker g hker
  exact eq_of_mul_inv_eq_one h2

/-- The transfer induced on the abelianization is surjective. -/
theorem lift_Ver_weil_surjective :
    Function.Surjective (Group.Abelianization.lift (Ver (-1))) := by
  intro r
  obtain ⟨g, hg⟩ := Ver_weil_surjective r
  exact ⟨Group.Abelianization.of g, by simpa using hg⟩

/-- The abelianization of the non-split real Weil group is the multiplicative
group of nonzero real numbers. -/
noncomputable def abEquivRealUnits : Group.Abelianization (WeilReal (-1)) ≃* ℝˣ :=
  MulEquiv.ofBijective (Group.Abelianization.lift (Ver (-1)))
    ⟨lift_Ver_weil_injective, lift_Ver_weil_surjective⟩

/-- Signed norm: the conjugation coset is sent to the negative norm. Unlike `Ver`,
this map also detects the split extension's nontrivial component. -/
noncomputable def signedNorm (ε : ℤˣ) : WeilReal ε →* ℝˣ where
  toFun
    | ⟨false, z⟩ => normSqUnit z
    | ⟨true, z⟩ => (-1 : ℝˣ) * normSqUnit z
  map_one' := by
    change normSqUnit 1 = 1
    exact normSqUnit.map_one
  map_mul' := by
    rintro ⟨b, z⟩ ⟨c, w⟩
    cases b <;> cases c
    · change normSqUnit (z * w) = normSqUnit z * normSqUnit w
      exact normSqUnit.map_mul z w
    · change (-1 : ℝˣ) * normSqUnit (conjugateUnit z * w) =
        normSqUnit z * ((-1 : ℝˣ) * normSqUnit w)
      rw [map_mul]
      have hconj : normSqUnit (conjugateUnit z) = normSqUnit z := by
        apply Units.ext
        simp [normSqUnit, Complex.normSq_conj]
      rw [hconj]
      ac_rfl
    · change (-1 : ℝˣ) * normSqUnit (z * w) =
        ((-1 : ℝˣ) * normSqUnit z) * normSqUnit w
      rw [map_mul]
      ac_rfl
    · change normSqUnit (signToComplex ε * conjugateUnit z * w) =
        ((-1 : ℝˣ) * normSqUnit z) * ((-1 : ℝˣ) * normSqUnit w)
      rw [map_mul, map_mul]
      apply Units.ext
      simp only [Units.val_mul, Units.val_neg, Units.val_one, normSqUnit,
        Units.val_mk0, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [signToComplex_normSq]
      rw [conjugateUnit_val, Complex.normSq_conj]
      ring_nf

@[simp] theorem signedNorm_value (ε : ℤˣ) (g : WeilReal ε) :
    ((signedNorm ε g : ℝˣ) : ℝ) =
      (if g.isJ then -1 else 1) * Complex.normSq (g.val : ℂ) := by
  rcases g with ⟨b, z⟩
  cases b <;> simp [signedNorm, normSqUnit, isJ, val]

theorem signedNorm_surjective (ε : ℤˣ) : Function.Surjective (signedNorm ε) := by
  intro x
  rcases lt_or_gt_of_ne x.ne_zero with hx | hx
  · have hpos : 0 < -(x : ℝ) := neg_pos.mpr hx
    let z : ℂˣ := Units.mk0 (Real.sqrt (-(x : ℝ)) : ℂ)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos)))
    refine ⟨⟨true, z⟩, ?_⟩
    apply Units.ext
    simp [signedNorm, normSqUnit, z, Complex.normSq_ofReal,
      Real.mul_self_sqrt (le_of_lt hpos)]
  · let z : ℂˣ := Units.mk0 (Real.sqrt (x : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hx)))
    refine ⟨⟨false, z⟩, ?_⟩
    apply Units.ext
    simp [signedNorm, normSqUnit, z, Complex.normSq_ofReal,
      Real.mul_self_sqrt (le_of_lt hx)]

theorem signedNorm_ker_iff (ε : ℤˣ) (g : WeilReal ε) :
    g ∈ (signedNorm ε).ker ↔ g.isJ = false ∧ Complex.normSq (g.val : ℂ) = 1 := by
  rcases g with ⟨b, z⟩
  cases b with
  | false =>
    change normSqUnit z = 1 ↔ (false : Bool) = false ∧ Complex.normSq (z : ℂ) = 1
    constructor
    · intro h
      refine ⟨rfl, ?_⟩
      have hv := congrArg Units.val h
      simpa [normSqUnit] using hv
    · intro h
      apply Units.ext
      exact h.2
  | true =>
    constructor
    · intro h
      have hv := signedNorm_value ε ⟨true, z⟩
      have h1 : ((signedNorm ε ⟨true, z⟩ : ℝˣ) : ℝ) = 1 := by
        simpa using congrArg (fun u : ℝˣ => (u : ℝ)) h
      rw [h1] at hv
      have hp : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
      simp only [isJ, val, ite_true] at hv
      linarith
    · intro h
      cases h.1

/-- The signed-norm kernel is killed in the abelianization by Hilbert 90. -/
theorem ab_of_eq_one_of_mem_signedNorm_ker (ε : ℤˣ) (g : WeilReal ε)
    (hg : g ∈ (signedNorm ε).ker) : Group.Abelianization.of g = 1 := by
  rcases (signedNorm_ker_iff ε g).mp hg with ⟨hJ, hnorm⟩
  obtain ⟨z, hz⟩ := hilbert90_circle g.val hnorm
  have hg_eq : g = inclC ε g.val := by
    rcases g with ⟨b, v⟩
    cases b with
    | false => rfl
    | true => exact (Bool.noConfusion hJ)
  calc Group.Abelianization.of g = Group.Abelianization.of (inclC ε g.val) := congrArg _ hg_eq
    _ = Group.Abelianization.of (j ε * inclC ε z * (j ε)⁻¹ * (inclC ε z)⁻¹) := by
      rw [j_commutator, hz]
    _ = 1 := by
      simp only [map_mul, map_inv]
      rw [mul_comm (Group.Abelianization.of (j ε))]
      simp [mul_assoc]

theorem lift_signedNorm_injective (ε : ℤˣ) :
    Function.Injective (Group.Abelianization.lift (signedNorm ε)) := by
  intro x y hxy
  have h1 : Group.Abelianization.lift (signedNorm ε) (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have h2 : x * y⁻¹ = 1 := by
    refine QuotientGroup.induction_on (x * y⁻¹) ?_ h1
    intro g hg
    change Group.Abelianization.of g = 1
    change signedNorm ε g = 1 at hg
    exact ab_of_eq_one_of_mem_signedNorm_ker ε g (by
      rw [MonoidHom.mem_ker]
      exact hg)
  exact eq_of_mul_inv_eq_one h2

theorem lift_signedNorm_surjective (ε : ℤˣ) :
    Function.Surjective (Group.Abelianization.lift (signedNorm ε)) := by
  intro r
  obtain ⟨g, hg⟩ := signedNorm_surjective ε r
  exact ⟨Group.Abelianization.of g, by simpa using hg⟩

/-- Both real Weil cocycles have the same abelianization, `ℝˣ`; the transfer map is
not the correct abelianization map for the split cocycle. -/
noncomputable def abEquivRealUnitsAll (ε : ℤˣ) : Group.Abelianization (WeilReal ε) ≃* ℝˣ :=
  MulEquiv.ofBijective (Group.Abelianization.lift (signedNorm ε))
    ⟨lift_signedNorm_injective ε, lift_signedNorm_surjective ε⟩

/-- **Exact image of the split transfer:** `Ver 1` reaches exactly the positive
real units. The forward direction uses positivity of complex norm-square; the
reverse direction takes a real square root in the identity component. -/
theorem split_transfer_image_iff_positive (r : ℝˣ) :
    (∃ g : WeilReal 1, Ver 1 g = r) ↔ 0 < (r : ℝ) := by
  constructor
  · rintro ⟨g, hg⟩
    have hv := Ver_value 1 g
    rw [congrArg (fun u : ℝˣ => (u : ℝ)) hg] at hv
    rcases g with ⟨b, z⟩
    cases b <;> simp [isJ, val, signToReal] at hv <;> rw [hv] <;>
      exact Complex.normSq_pos.mpr z.ne_zero
  · intro hr
    have hsqrt_ne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    let z : ℂˣ := Units.mk0 (Real.sqrt (r : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr hsqrt_ne)
    refine ⟨⟨false, z⟩, ?_⟩
    apply Units.ext
    simp [Ver, normSqUnit, z, Complex.normSq_ofReal,
      Real.mul_self_sqrt (le_of_lt hr)]

/-- For the split cocycle, transfer sends the nontrivial component class `j` to `1`.
Thus this transfer cannot be injective on the abelianization. -/
theorem split_transfer_not_injective :
    ¬ Function.Injective (Group.Abelianization.lift (Ver 1)) := by
  intro hinj
  have hmap : Group.Abelianization.lift (Ver 1) (Group.Abelianization.of (j 1)) =
      Group.Abelianization.lift (Ver 1) 1 := by
    have hl : Group.Abelianization.lift (Ver 1) (Group.Abelianization.of (j 1)) = Ver 1 (j 1) := by simp
    rw [hl, map_one]
    apply Units.ext
    simp [Ver, j, normSqUnit, signToReal]
  have hclass : Group.Abelianization.of (j 1) = 1 := hinj hmap
  have hproj := congrArg (Group.Abelianization.lift (proj 1)) hclass
  have hne : proj 1 (j 1) ≠ 1 := by change (-1 : ℤˣ) ≠ 1; norm_num
  exact hne (by simpa using hproj)

/-- At the split cocycle, transfer misses all negative real units: every group element,
and hence every abelianization class, is sent to a positive real number. -/
theorem split_transfer_not_surjective :
    ¬ Function.Surjective (Group.Abelianization.lift (Ver 1)) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (-1 : ℝˣ)
  have himage : ∃ g : WeilReal 1, Ver 1 g = (-1 : ℝˣ) := by
    refine QuotientGroup.induction_on x ?_ hx
    intro g hg
    exact ⟨g, hg⟩
  have hpositive := (split_transfer_image_iff_positive (-1)).mp himage
  norm_num at hpositive

/-- Transfer on the abelianization is bijective precisely for the nonsplit cocycle.
The quotient abelianization itself is isomorphic to `ℝˣ` in both cases. -/
theorem lift_Ver_bijective_iff (ε : ℤˣ) :
    Function.Bijective (Group.Abelianization.lift (Ver ε)) ↔ ε = -1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · constructor
    · intro h
      exact False.elim (split_transfer_not_surjective h.2)
    · intro h
      cases h
  · constructor
    · intro _
      rfl
    · intro _
      exact abEquivRealUnits.bijective

end WeilReal

end InfoGeometry.Arithmetic.LocalWeilReal
