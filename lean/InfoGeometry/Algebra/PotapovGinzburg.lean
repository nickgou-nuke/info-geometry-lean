/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceDecomposition
import Mathlib.Algebra.Group.Units.Basic

/-!
# Certified-unit Potapov–Ginzburg charts

For `q = 1 - p`, the numerator is `p * w + q` and the denominator is
`q * w + p`. The chart multiplies the numerator by the certified inverse of
the denominator on the right. Every multiplication retains its order in an
arbitrary, possibly noncommutative, ring.

Idempotency of `p` makes the chart an involution on its denominator-unit
domain. Input inversion exchanges the complementary charts whenever the
input and the numerator are units. Identifying that value with the inverse
of the original chart additionally requires that original chart's
denominator to be a unit.

The final section constructs the denominator unit from a two-sided inverse
in the complementary Peirce corner. No ambient inverse of a nonunit corner
element is used.
-/

namespace InfoGeometry.Algebra.PotapovGinzburg

open InfoGeometry.Core.PeirceDecomposition

noncomputable section

variable {A : Type*} [Ring A]

/-- The numerator of the right-fraction PG chart. -/
def numerator (p w : A) : A := p * w + complementIdempotent p

/-- The denominator of the right-fraction PG chart. -/
def denominator (p w : A) : A := complementIdempotent p * w + p

/-- The PG chart on its genuine denominator-unit domain. -/
def transform (p w : A) (hD : IsUnit (denominator p w)) : A :=
  numerator p w * (↑(hD.unit⁻¹) : A)

@[simp] theorem numerator_complement (p w : A) :
    numerator (complementIdempotent p) w = denominator p w := by
  simp [numerator, denominator, complementIdempotent]

@[simp] theorem denominator_complement (p w : A) :
    denominator (complementIdempotent p) w = numerator p w := by
  simp [numerator, denominator, complementIdempotent]

theorem denominator_mul_inverse (p w : A) (hD : IsUnit (denominator p w)) :
    denominator p w * (↑(hD.unit⁻¹) : A) = 1 := by
  simpa only [hD.unit_spec] using Units.mul_inv hD.unit

theorem inverse_mul_denominator (p w : A) (hD : IsUnit (denominator p w)) :
    (↑(hD.unit⁻¹) : A) * denominator p w = 1 := by
  simpa only [hD.unit_spec] using Units.inv_mul hD.unit

/-- The chart is the unique solution of this ordered right-multiplication
equation. -/
theorem transform_mul_denominator (p w : A) (hD : IsUnit (denominator p w)) :
    transform p w hD * denominator p w = numerator p w := by
  rw [transform, mul_assoc, inverse_mul_denominator p w hD, mul_one]

theorem transform_eq_iff (p w : A) (hD : IsUnit (denominator p w)) (x : A) :
    transform p w hD = x ↔ numerator p w = x * denominator p w := by
  constructor
  · intro h
    rw [← h, transform_mul_denominator]
  · intro h
    calc
      transform p w hD = numerator p w * (↑(hD.unit⁻¹) : A) := rfl
      _ = (x * denominator p w) * (↑(hD.unit⁻¹) : A) := by rw [h]
      _ = x := by rw [mul_assoc, denominator_mul_inverse p w hD, mul_one]

/-- The first ordered row of the chart involution. -/
theorem numerator_routing (p w : A) (hp : p * p = p) :
    p * numerator p w + complementIdempotent p * denominator p w = w := by
  simp only [numerator, denominator, mul_add, ← mul_assoc, hp,
    idempotent_mul_complement p hp, complementIdempotent_sq p hp,
    complement_mul_idempotent p hp, add_zero]
  rw [← add_mul, add_complementIdempotent, one_mul]

/-- The second ordered row of the chart involution. -/
theorem denominator_routing (p w : A) (hp : p * p = p) :
    complementIdempotent p * numerator p w + p * denominator p w = 1 := by
  simp only [numerator, denominator, mul_add, ← mul_assoc, hp,
    idempotent_mul_complement p hp, complementIdempotent_sq p hp,
    complement_mul_idempotent p hp, zero_mul, zero_add,
    complementIdempotent_add]

theorem numerator_transform_mul_denominator (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    numerator p (transform p w hD) * denominator p w = w := by
  calc
    numerator p (transform p w hD) * denominator p w =
        p * (transform p w hD * denominator p w) +
          complementIdempotent p * denominator p w := by
            simp only [numerator, add_mul, mul_assoc]
    _ = p * numerator p w + complementIdempotent p * denominator p w := by
      rw [transform_mul_denominator]
    _ = w := numerator_routing p w hp

theorem denominator_transform_mul_denominator (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    denominator p (transform p w hD) * denominator p w = 1 := by
  calc
    denominator p (transform p w hD) * denominator p w =
        complementIdempotent p * (transform p w hD * denominator p w) +
          p * denominator p w := by
            simp only [denominator, add_mul, mul_assoc]
    _ = complementIdempotent p * numerator p w + p * denominator p w := by
      rw [transform_mul_denominator]
    _ = 1 := denominator_routing p w hp

theorem numerator_transform (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    numerator p (transform p w hD) = w * (↑(hD.unit⁻¹) : A) := by
  calc
    numerator p (transform p w hD) =
        (numerator p (transform p w hD) * denominator p w) *
          (↑(hD.unit⁻¹) : A) := by
            rw [mul_assoc, denominator_mul_inverse p w hD, mul_one]
    _ = w * (↑(hD.unit⁻¹) : A) := by
      rw [numerator_transform_mul_denominator p w hp hD]

/-- The transformed denominator is the original denominator's inverse. -/
theorem denominator_transform (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    denominator p (transform p w hD) = (↑(hD.unit⁻¹) : A) := by
  calc
    denominator p (transform p w hD) =
        (denominator p (transform p w hD) * denominator p w) *
          (↑(hD.unit⁻¹) : A) := by
            rw [mul_assoc, denominator_mul_inverse p w hD, mul_one]
    _ = (↑(hD.unit⁻¹) : A) := by
      rw [denominator_transform_mul_denominator p w hp hD, one_mul]

theorem isUnit_denominator_transform (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    IsUnit (denominator p (transform p w hD)) :=
  ⟨hD.unit⁻¹, (denominator_transform p w hp hD).symm⟩

/-- PG is an involution on its actual domain; no unit assumption on `w` is
needed. -/
theorem transform_involutive (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    transform p (transform p w hD) (isUnit_denominator_transform p w hp hD) = w := by
  apply (transform_eq_iff _ _ _ _).2
  rw [numerator_transform p w hp hD, denominator_transform p w hp hD]

/-- The native equivalence of the denominator-unit chart domain with itself. -/
def chartEquiv (p : A) (hp : p * p = p) :
    {w : A // IsUnit (denominator p w)} ≃ {w : A // IsUnit (denominator p w)} where
  toFun w := ⟨transform p w.1 w.2, isUnit_denominator_transform p w.1 hp w.2⟩
  invFun w := ⟨transform p w.1 w.2, isUnit_denominator_transform p w.1 hp w.2⟩
  left_inv w := Subtype.ext (transform_involutive p w.1 hp w.2)
  right_inv w := Subtype.ext (transform_involutive p w.1 hp w.2)

/-- When both chart factors are units, their ordered quotient is a native
unit of the ambient ring. -/
def transformUnit (p w : A) (hN : IsUnit (numerator p w))
    (hD : IsUnit (denominator p w)) : Aˣ := hN.unit * hD.unit⁻¹

@[simp] theorem coe_transformUnit (p w : A) (hN : IsUnit (numerator p w))
    (hD : IsUnit (denominator p w)) :
    (transformUnit p w hN hD : A) = transform p w hD := by
  simp only [transformUnit, transform, Units.val_mul, hN.unit_spec]

/-- Within its domain, the chart value is a unit exactly when its numerator
is a unit. -/
theorem isUnit_transform_iff (p w : A) (hD : IsUnit (denominator p w)) :
    IsUnit (transform p w hD) ↔ IsUnit (numerator p w) := by
  constructor
  · intro h
    rw [← transform_mul_denominator p w hD]
    exact h.mul hD
  · intro hN
    exact ⟨transformUnit p w hN hD, coe_transformUnit p w hN hD⟩

theorem isUnit_denominator_complement (p w : A) (hN : IsUnit (numerator p w)) :
    IsUnit (denominator (complementIdempotent p) w) := by
  simpa only [denominator_complement] using hN

/-- Complementation inverts the chart when both original chart factors are
units. This statement does not require idempotency. -/
theorem transform_complement_eq_inverse (p w : A) (hN : IsUnit (numerator p w))
    (hD : IsUnit (denominator p w)) :
    transform (complementIdempotent p) w (isUnit_denominator_complement p w hN) =
      (↑((transformUnit p w hN hD)⁻¹) : A) := by
  apply (transform_eq_iff _ _ _ _).2
  rw [numerator_complement, denominator_complement]
  have hNinv : (↑(hN.unit⁻¹) : A) * numerator p w = 1 := by
    simpa only [hN.unit_spec] using Units.inv_mul hN.unit
  simp only [transformUnit, mul_inv_rev, inv_inv, Units.val_mul, hD.unit_spec]
  rw [mul_assoc, hNinv, mul_one]

/-- Input inversion converts the numerator to the complementary denominator,
with the inverse input still on the right. -/
theorem numerator_inv (p : A) (u : Aˣ) :
    numerator p (↑(u⁻¹) : A) = denominator p (u : A) * (↑(u⁻¹) : A) := by
  simp only [numerator, denominator, add_mul, mul_assoc, Units.mul_inv, mul_one]
  exact add_comm _ _

theorem denominator_inv (p : A) (u : Aˣ) :
    denominator p (↑(u⁻¹) : A) = numerator p (u : A) * (↑(u⁻¹) : A) := by
  simp only [numerator, denominator, add_mul, mul_assoc, Units.mul_inv, mul_one]
  exact add_comm _ _

/-- The numerator-unit hypothesis constructs the inverse-input chart domain. -/
theorem isUnit_denominator_inv (p : A) (u : Aˣ)
    (hN : IsUnit (numerator p (u : A))) :
    IsUnit (denominator p (↑(u⁻¹) : A)) := by
  rw [denominator_inv]
  exact hN.mul (u⁻¹).isUnit

/-- The valid inversion identity only needs the input and numerator to be
units. It does not assert that the original denominator is a unit. -/
theorem transform_inv_eq_complement (p : A) (u : Aˣ)
    (hN : IsUnit (numerator p (u : A))) :
    transform p (↑(u⁻¹) : A) (isUnit_denominator_inv p u hN) =
      transform (complementIdempotent p) (u : A)
        (isUnit_denominator_complement p (u : A) hN) := by
  apply (transform_eq_iff _ _ _ _).2
  rw [numerator_inv, denominator_inv, ← mul_assoc]
  have hmul := transform_mul_denominator (complementIdempotent p) (u : A)
    (isUnit_denominator_complement p (u : A) hN)
  rw [numerator_complement, denominator_complement] at hmul
  rw [hmul]

/-- To identify input inversion with inversion of the original chart, its
denominator must additionally be a unit. -/
theorem transform_inv_eq_inverse (p : A) (u : Aˣ)
    (hN : IsUnit (numerator p (u : A))) (hD : IsUnit (denominator p (u : A))) :
    transform p (↑(u⁻¹) : A) (isUnit_denominator_inv p u hN) =
      (↑((transformUnit p (u : A) hN hD)⁻¹) : A) :=
  (transform_inv_eq_complement p u hN).trans
    (transform_complement_eq_inverse p (u : A) hN hD)

/-! ## Lower-triangular factorization of the chart denominator -/

/-- The off-diagonal lower Peirce block gives a genuine shear unit, with
explicit inverse `1 - component01 p w`. -/
theorem isUnit_one_add_component01 (p w : A) (hp : p * p = p) :
    IsUnit (1 + component01 p w) := by
  refine ⟨⟨1 + component01 p w, 1 - component01 p w, ?_, ?_⟩, rfl⟩
  · noncomm_ring [component01_sq_eq_zero p w hp]
  · noncomm_ring [component01_sq_eq_zero p w hp]

/-- Exact ordered factorization `D = (1 + c) * (p + d)`, where
`c = q * w * p` and `d = q * w * q`. -/
theorem denominator_eq_shear_mul_padded (p w : A) (hp : p * p = p) :
    denominator p w = (1 + component01 p w) * (p + component00 p w) := by
  have hcp : component01 p w * p = component01 p w := by
    rw [component01, mul_assoc, hp]
  have hcd : component01 p w * component00 p w = 0 := by
    calc
      component01 p w * component00 p w =
          complementIdempotent p * w * (p * complementIdempotent p) *
            w * complementIdempotent p := by
              simp only [component01, component00, mul_assoc]
      _ = 0 := by rw [idempotent_mul_complement p hp]; simp
  have hsum : component01 p w + component00 p w = complementIdempotent p * w := by
    simp only [component01, component00, ← mul_add, add_complementIdempotent, mul_one]
  calc
    denominator p w = p + (component01 p w + component00 p w) := by
      rw [hsum, denominator, add_comm]
    _ = (1 + component01 p w) * (p + component00 p w) := by
      rw [add_mul, one_mul, mul_add, hcp, hcd, add_zero]
      abel

/-- Invertibility of the padded `00` block suffices for the actual PG
denominator. The off-diagonal block imposes no extra invertibility condition. -/
theorem isUnit_denominator_of_padded (p w : A) (hp : p * p = p)
    (hpad : IsUnit (p + component00 p w)) : IsUnit (denominator p w) := by
  rw [denominator_eq_shear_mul_padded p w hp]
  exact (isUnit_one_add_component01 p w hp).mul hpad

/-! ## Constructing the denominator inverse from the complementary corner -/

/-- The explicit lower-triangular expression is a right inverse. Its
Only the left support and the right corner-inverse law are needed. -/
theorem denominator_mul_corner_inverse (p w e : A) (hp : p * p = p)
    (hQe : complementIdempotent p * e = e)
    (hde : component00 p w * e = complementIdempotent p) :
    denominator p w * (p + e - e * component01 p w) = 1 := by
  have hpe : p * e = 0 := by
    calc
      p * e = e - complementIdempotent p * e := by
        simp only [complementIdempotent]
        noncomm_ring
      _ = 0 := by rw [hQe, sub_self]
  have hwe : complementIdempotent p * w * e = complementIdempotent p := by
    calc
      complementIdempotent p * w * e =
          complementIdempotent p * w * (complementIdempotent p * e) := by rw [hQe]
      _ = component00 p w * e := by simp only [component00, mul_assoc]
      _ = complementIdempotent p := hde
  have hDp : denominator p w * p = component01 p w + p := by
    simp only [denominator, component01, add_mul, hp]
  have hDe : denominator p w * e = complementIdempotent p := by
    rw [denominator, add_mul, hpe, add_zero, hwe]
  have hQc : complementIdempotent p * component01 p w = component01 p w := by
    simp only [component01, ← mul_assoc, complementIdempotent_sq p hp]
  have hDec : denominator p w * (e * component01 p w) = component01 p w := by
    rw [← mul_assoc, hDe, hQc]
  calc
    denominator p w * (p + e - e * component01 p w) =
        denominator p w * p + denominator p w * e -
          denominator p w * (e * component01 p w) := by rw [mul_sub, mul_add]
    _ = (component01 p w + p) + complementIdempotent p - component01 p w := by
      rw [hDp, hDe, hDec]
    _ = p + complementIdempotent p := by abel
    _ = 1 := add_complementIdempotent p

/-- The same ordered corner expression is a left inverse. -/
theorem corner_inverse_mul_denominator (p w e : A) (hp : p * p = p)
    (heQ : e * complementIdempotent p = e)
    (hed : e * component00 p w = complementIdempotent p) :
    (p + e - e * component01 p w) * denominator p w = 1 := by
  have hep : e * p = 0 := by
    calc
      e * p = e - e * complementIdempotent p := by
        simp only [complementIdempotent]
        noncomm_ring
      _ = 0 := by rw [heQ, sub_self]
  have hpD : p * denominator p w = p := by
    rw [denominator, mul_add, ← mul_assoc,
      idempotent_mul_complement p hp, zero_mul, zero_add, hp]
  have hsum : component01 p w + component00 p w = complementIdempotent p * w := by
    simp only [component01, component00, ← mul_add, add_complementIdempotent, mul_one]
  have heD : e * denominator p w = e * component01 p w + complementIdempotent p := by
    calc
      e * denominator p w = e * (complementIdempotent p * w) := by
        rw [denominator, mul_add, hep, add_zero]
      _ = e * (component01 p w + component00 p w) := by rw [hsum]
      _ = e * component01 p w + complementIdempotent p := by rw [mul_add, hed]
  have hcQ : component01 p w * complementIdempotent p = 0 := by
    rw [component01, mul_assoc, idempotent_mul_complement p hp, mul_zero]
  have hcp : component01 p w * p = component01 p w := by
    rw [component01, mul_assoc, hp]
  have hcD : component01 p w * denominator p w = component01 p w := by
    rw [denominator, mul_add, ← mul_assoc, hcQ, zero_mul, zero_add, hcp]
  calc
    (p + e - e * component01 p w) * denominator p w =
        p * denominator p w + e * denominator p w -
          (e * component01 p w) * denominator p w := by rw [sub_mul, add_mul]
    _ = p + (e * component01 p w + complementIdempotent p) -
        e * component01 p w := by rw [hpD, heD, mul_assoc, hcD]
    _ = p + complementIdempotent p := by abel
    _ = 1 := add_complementIdempotent p

/-- A corner inverse produces a certified ambient denominator unit. -/
def denominatorUnitOfCornerInverse (p w e : A) (hp : p * p = p)
    (hQe : complementIdempotent p * e = e)
    (heQ : e * complementIdempotent p = e)
    (hde : component00 p w * e = complementIdempotent p)
    (hed : e * component00 p w = complementIdempotent p) : Aˣ where
  val := denominator p w
  inv := p + e - e * component01 p w
  val_inv := denominator_mul_corner_inverse p w e hp hQe hde
  inv_val := corner_inverse_mul_denominator p w e hp heQ hed

/-- The certified PG chart agrees with the explicit Peirce triangular inverse. -/
theorem transform_eq_of_corner_inverse (p w e : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w))
    (heQ : e * complementIdempotent p = e)
    (hed : e * component00 p w = complementIdempotent p) :
    transform p w hD = numerator p w * (p + e - e * component01 p w) := by
  apply (transform_eq_iff _ _ _ _).2
  rw [mul_assoc, corner_inverse_mul_denominator p w e hp heQ hed, mul_one]

/-- Ordered Schur readout of the PG chart in the four existing Peirce sectors.
The upper-left term is `a - b * e * c`; no factors commute by assumption. -/
theorem transform_eq_peirce_schur (p w e : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w))
    (hQe : complementIdempotent p * e = e)
    (heQ : e * complementIdempotent p = e)
    (hed : e * component00 p w = complementIdempotent p) :
    transform p w hD =
      component11 p w - component10 p w * e * component01 p w +
        component10 p w * e - e * component01 p w + e := by
  rw [transform_eq_of_corner_inverse p w e hp hD heQ hed]
  have hNp : numerator p w * p = component11 p w := by
    simp only [numerator, component11, add_mul, complement_mul_idempotent p hp, add_zero]
  have hNe : numerator p w * e = component10 p w * e + e := by
    simp only [numerator, component10, add_mul, mul_assoc, hQe]
  calc
    numerator p w * (p + e - e * component01 p w) =
        numerator p w * p + numerator p w * e -
          (numerator p w * e) * component01 p w := by
            rw [mul_sub, mul_add, mul_assoc]
    _ = component11 p w + (component10 p w * e + e) -
        (component10 p w * e + e) * component01 p w := by rw [hNp, hNe]
    _ = _ := by noncomm_ring

end

end InfoGeometry.Algebra.PotapovGinzburg
