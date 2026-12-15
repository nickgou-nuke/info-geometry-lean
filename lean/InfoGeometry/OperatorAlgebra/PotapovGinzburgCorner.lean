/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar

/-! # Constructed PG corner inverses and the ordered left defect

The inverse in the complementary Peirce corner is obtained by compressing
the inverse of the actual padded unit p + q*w*q. The existing bi-contractive
Gram bounds provide that unit in a unital C⋆-algebra.

For the left chart factors E = p - w*q and F = w*p - q, the ordered
factorization is E = (p-d)*(1-b), where d=q*w*q and b=p*w*q. A supported
two-sided corner inverse e gives E⁻¹ = p-b*e-e. The routing identity E*N=F*D
then proves the left defect congruence and its inverse sandwich for the
existing right-fraction PG transform. No factors are commuted, no ambient
inverse of the nonunit corner d is used, and no inverse of w is required.
-/

namespace InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar

open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Algebra.PotapovGinzburg

noncomputable section

section Ring

variable {A : Type*} [Ring A]

/-- Compress an actual ambient unit inverse into the complementary corner. -/
def cornerInverseOfPaddedUnit (p : A) (u : Aˣ) : A :=
  complementIdempotent p * (↑(u⁻¹) : A) * complementIdempotent p

/-- The existing graph-chart theorem at Z=0 gives both support laws and
both inverse laws for the actual PG corner. -/
theorem cornerInverseOfPaddedUnit_spec (p w : A) (hp : p * p = p)
    (u : Aˣ) (hu : (u : A) = p + component00 p w) :
    complementIdempotent p * cornerInverseOfPaddedUnit p u = cornerInverseOfPaddedUnit p u ∧
      cornerInverseOfPaddedUnit p u * complementIdempotent p = cornerInverseOfPaddedUnit p u ∧
      cornerInverseOfPaddedUnit p u * component00 p w = complementIdempotent p ∧
      component00 p w * cornerInverseOfPaddedUnit p u = complementIdempotent p := by
  have hden : PeirceMoebiusCocycle.denominator p w 0 = component00 p w := by
    simp only [PeirceMoebiusCocycle.denominator, PeirceMoebiusCocycle.graph,
      PeirceSpine.conePlus, component00, complementIdempotent,
      mul_zero, zero_mul, zero_add]
  have hnative := PeirceMoebiusCocycle.inverse_of_padded_unit hp w 0 u
    (by simpa only [hden] using hu)
  simpa only [hden, cornerInverseOfPaddedUnit, PeirceSpine.peirce00,
    component00, complementIdempotent] using hnative

/-- The actual certified denominator inverse agrees with the ordered
lower-triangular corner expression. -/
theorem denominator_inverse_eq_of_corner_inverse (p w e : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w))
    (heQ : e * complementIdempotent p = e)
    (hed : e * component00 p w = complementIdempotent p) :
    (↑(hD.unit⁻¹) : A) = p - e * component01 p w + e := by
  have hleft := corner_inverse_mul_denominator p w e hp heQ hed
  calc
    (↑(hD.unit⁻¹) : A) =
        (p + e - e * component01 p w) * denominator p w * (↑(hD.unit⁻¹) : A) := by
      rw [hleft, one_mul]
    _ = p + e - e * component01 p w := by
      rw [mul_assoc, denominator_mul_inverse p w hD, mul_one]
    _ = p - e * component01 p w + e := by abel

/-- The left denominator associated with the existing right-fraction chart. -/
def leftDenominator (p w : A) : A := p - w * complementIdempotent p

/-- The left numerator with the same signed-metric convention. -/
def leftNumerator (p w : A) : A := w * p - complementIdempotent p

/-- The order of the two factors is essential: the signed diagonal factor
is on the left of the upper shear. -/
theorem leftDenominator_eq_signed_corner_mul_shear (p w : A) (hp : p * p = p) :
    leftDenominator p w = (p - component00 p w) * (1 - component10 p w) := by
  simp only [leftDenominator, component00, component10, complementIdempotent]
  noncomm_ring [hp, idempotent_mul_nested p hp]

/-- The same factorization through the existing fundamental symmetry J. -/
theorem leftDenominator_eq_fundamental_mul_padded_mul_shear
    (p w : A) (hp : p * p = p) :
    leftDenominator p w =
      PeirceSpine.invS p * (p + component00 p w) * (1 - component10 p w) := by
  simp only [leftDenominator, PeirceSpine.invS, component00, component10,
    complementIdempotent]
  noncomm_ring [hp, idempotent_mul_nested p hp]

/-- The explicit left-chart inverse is a right inverse. Only the left
support and the right corner-inverse law are needed for this direction. -/
theorem leftDenominator_mul_corner_inverse (p w e : A) (hp : p * p = p)
    (hQe : complementIdempotent p * e = e)
    (hde : component00 p w * e = complementIdempotent p) :
    leftDenominator p w * (p - component10 p w * e - e) = 1 := by
  have hpe : p * e = 0 := by
    calc
      p * e = e - complementIdempotent p * e := by
        simp only [complementIdempotent]
        noncomm_ring
      _ = 0 := by rw [hQe, sub_self]
  have hEp : leftDenominator p w * p = p := by
    rw [leftDenominator, sub_mul, hp, mul_assoc,
      complement_mul_idempotent p hp, mul_zero, sub_zero]
  have hpb : p * component10 p w = component10 p w := by
    simp only [component10, ← mul_assoc, hp]
  have hQb : complementIdempotent p * component10 p w = 0 := by
    simp only [component10, ← mul_assoc, complement_mul_idempotent p hp, zero_mul]
  have hEb : leftDenominator p w * component10 p w = component10 p w := by
    rw [leftDenominator, sub_mul, hpb, mul_assoc, hQb, mul_zero, sub_zero]
  have hsum : component10 p w + component00 p w = w * complementIdempotent p := by
    simp only [component10, component00, ← add_mul, add_complementIdempotent, one_mul]
  have hEe : leftDenominator p w * e =
      -(component10 p w * e + complementIdempotent p) := by
    rw [leftDenominator, sub_mul, hpe, zero_sub, ← hsum, add_mul, hde]
  calc
    leftDenominator p w * (p - component10 p w * e - e) =
        p - component10 p w * e -
          -(component10 p w * e + complementIdempotent p) := by
      rw [mul_sub, mul_sub, hEp, ← mul_assoc, hEb, hEe]
    _ = p + complementIdempotent p := by abel
    _ = 1 := add_complementIdempotent p

/-- The same explicit expression is a left inverse, with the opposite
support and corner-inverse laws. -/
theorem corner_inverse_mul_leftDenominator (p w e : A) (hp : p * p = p)
    (heQ : e * complementIdempotent p = e)
    (hed : e * component00 p w = complementIdempotent p) :
    (p - component10 p w * e - e) * leftDenominator p w = 1 := by
  have hep : e * p = 0 := by
    calc
      e * p = e - e * complementIdempotent p := by
        simp only [complementIdempotent]
        noncomm_ring
      _ = 0 := by rw [heQ, sub_self]
  have hpE : p * leftDenominator p w = p - component10 p w := by
    rw [leftDenominator, mul_sub, hp, component10, mul_assoc]
  have hewq : e * (w * complementIdempotent p) = complementIdempotent p := by
    calc
      e * (w * complementIdempotent p) =
          (e * complementIdempotent p) * w * complementIdempotent p := by
        rw [heQ, mul_assoc]
      _ = e * component00 p w := by simp only [component00, mul_assoc]
      _ = complementIdempotent p := hed
  have heE : e * leftDenominator p w = -complementIdempotent p := by
    rw [leftDenominator, mul_sub, hep, hewq, zero_sub]
  have hbQ : component10 p w * complementIdempotent p = component10 p w := by
    rw [component10, mul_assoc, complementIdempotent_sq p hp]
  have hbeE : (component10 p w * e) * leftDenominator p w = -component10 p w := by
    rw [mul_assoc, heE, mul_neg, hbQ]
  calc
    (p - component10 p w * e - e) * leftDenominator p w =
        (p - component10 p w) - -component10 p w - -complementIdempotent p := by
      rw [sub_mul, sub_mul, hpE, hbeE, heE]
    _ = p + complementIdempotent p := by abel
    _ = 1 := add_complementIdempotent p

/-- A two-sided complementary-corner inverse constructs an actual ambient
unit for E, including its correctly ordered explicit inverse. -/
def leftDenominatorUnitOfCornerInverse (p w e : A) (hp : p * p = p)
    (hQe : complementIdempotent p * e = e)
    (heQ : e * complementIdempotent p = e)
    (hde : component00 p w * e = complementIdempotent p)
    (hed : e * component00 p w = complementIdempotent p) : Aˣ where
  val := leftDenominator p w
  inv := p - component10 p w * e - e
  val_inv := leftDenominator_mul_corner_inverse p w e hp hQe hde
  inv_val := corner_inverse_mul_leftDenominator p w e hp heQ hed

theorem leftDenominator_inverse_eq_of_corner_inverse (p w e : A) (hp : p * p = p)
    (hE : IsUnit (leftDenominator p w))
    (heQ : e * complementIdempotent p = e)
    (hed : e * component00 p w = complementIdempotent p) :
    (↑(hE.unit⁻¹) : A) = p - component10 p w * e - e := by
  have hleft := corner_inverse_mul_leftDenominator p w e hp heQ hed
  have hright : leftDenominator p w * (↑(hE.unit⁻¹) : A) = 1 := by
    simpa only [hE.unit_spec] using Units.mul_inv hE.unit
  calc
    (↑(hE.unit⁻¹) : A) =
        (p - component10 p w * e - e) * leftDenominator p w * (↑(hE.unit⁻¹) : A) := by
      rw [hleft, one_mul]
    _ = p - component10 p w * e - e := by rw [mul_assoc, hright, mul_one]

/-- The ordered cross-multiplication identity underlying the left PG chart. -/
theorem leftDenominator_mul_numerator (p w : A) (hp : p * p = p) :
    leftDenominator p w * numerator p w = leftNumerator p w * denominator p w := by
  simp only [leftDenominator, leftNumerator, numerator, denominator, complementIdempotent]
  noncomm_ring [hp, idempotent_mul_nested p hp]

/-- The already certified right-fraction chart also solves the left equation. -/
theorem leftDenominator_mul_transform (p w : A) (hp : p * p = p)
    (hD : IsUnit (denominator p w)) :
    leftDenominator p w * transform p w hD = leftNumerator p w := by
  rw [transform, ← mul_assoc, leftDenominator_mul_numerator p w hp,
    mul_assoc, denominator_mul_inverse p w hD, mul_one]

end Ring

section StarRing

variable {A : Type*} [Ring A] [StarRing A]

/-- The left PG Gram difference is the second signed-metric defect. -/
theorem leftDenominator_gram_sub_leftNumerator_gram
    (p w : A) (hp : IsStarProjection p) :
    leftDenominator p w * star (leftDenominator p w) -
      leftNumerator p w * star (leftNumerator p w) =
        fundamental p - w * fundamental p * star w := by
  have hp2 : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  simp only [leftDenominator, leftNumerator, fundamental, PeirceSpine.invS,
    complementIdempotent, star_sub, star_mul, star_one, hps]
  noncomm_ring [hp2]

/-- Exact left defect congruence. It holds already on the existing
denominator-unit domain and does not assume invertibility of E. -/
theorem transform_left_defect_congruence (p w : A) (hp : IsStarProjection p)
    (hD : IsUnit (denominator p w)) :
    leftDenominator p w *
        (1 - transform p w hD * star (transform p w hD)) * star (leftDenominator p w) =
      fundamental p - w * fundamental p * star w := by
  have hES := leftDenominator_mul_transform p w hp.isIdempotentElem hD
  have hstar : star (transform p w hD) * star (leftDenominator p w) =
      star (leftNumerator p w) := by
    simpa only [star_mul] using congrArg star hES
  calc
    leftDenominator p w *
        (1 - transform p w hD * star (transform p w hD)) * star (leftDenominator p w) =
      leftDenominator p w * star (leftDenominator p w) -
        (leftDenominator p w * transform p w hD) *
          (star (transform p w hD) * star (leftDenominator p w)) := by noncomm_ring
    _ = leftDenominator p w * star (leftDenominator p w) -
        leftNumerator p w * star (leftNumerator p w) := by rw [hES, hstar]
    _ = fundamental p - w * fundamental p * star w :=
      leftDenominator_gram_sub_leftNumerator_gram p w hp

/-- The actual left inverse sandwich, retaining the noncommutative order
E⁻¹ * defect * (E⁻¹)*. -/
theorem transform_left_defect (p w : A) (hp : IsStarProjection p)
    (hD : IsUnit (denominator p w)) (hE : IsUnit (leftDenominator p w)) :
    1 - transform p w hD * star (transform p w hD) =
      (↑(hE.unit⁻¹) : A) *
        (fundamental p - w * fundamental p * star w) * star (↑(hE.unit⁻¹) : A) := by
  have hleft : (↑(hE.unit⁻¹) : A) * leftDenominator p w = 1 := by
    simpa only [hE.unit_spec] using Units.inv_mul hE.unit
  have hstar : star (leftDenominator p w) * star (↑(hE.unit⁻¹) : A) = 1 := by
    simpa only [star_mul, star_one] using congrArg star hleft
  calc
    1 - transform p w hD * star (transform p w hD) =
      ((↑(hE.unit⁻¹) : A) * leftDenominator p w) *
        (1 - transform p w hD * star (transform p w hD)) *
          (star (leftDenominator p w) * star (↑(hE.unit⁻¹) : A)) := by
      rw [hleft, hstar, one_mul, mul_one]
    _ = (↑(hE.unit⁻¹) : A) *
        (leftDenominator p w *
          (1 - transform p w hD * star (transform p w hD)) * star (leftDenominator p w)) *
            star (↑(hE.unit⁻¹) : A) := by simp only [mul_assoc]
    _ = _ := by rw [transform_left_defect_congruence p w hp hD]

end StarRing

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Both signed inequalities construct the padded corner as an actual unit. -/
theorem isUnit_padded_of_biContractive (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) : IsUnit (p + component00 p w) :=
  isUnit_of_gram_lower_bounds _
    (padded_gram_lower_bounds p w hp h).1 (padded_gram_lower_bounds p w hp h).2

/-- The actual corner inverse extracted from the bi-contractive padded unit. -/
def cornerInverseOfBiContractive (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) : A :=
  cornerInverseOfPaddedUnit p (isUnit_padded_of_biContractive p w hp h).unit

theorem cornerInverseOfBiContractive_spec (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) :
    complementIdempotent p * cornerInverseOfBiContractive p w hp h =
        cornerInverseOfBiContractive p w hp h ∧
      cornerInverseOfBiContractive p w hp h * complementIdempotent p =
        cornerInverseOfBiContractive p w hp h ∧
      cornerInverseOfBiContractive p w hp h * component00 p w = complementIdempotent p ∧
      component00 p w * cornerInverseOfBiContractive p w hp h = complementIdempotent p :=
  cornerInverseOfPaddedUnit_spec p w hp.isIdempotentElem
    (isUnit_padded_of_biContractive p w hp h).unit
    (isUnit_padded_of_biContractive p w hp h).unit_spec

/-- The automatically certified PG denominator has the explicit ordered
inverse constructed from the same actual corner inverse. -/
theorem biContractive_denominator_inverse_eq (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) :
    (↑((isUnit_denominator_of_biContractive p w hp h).unit⁻¹) : A) =
      p - cornerInverseOfBiContractive p w hp h * component01 p w +
        cornerInverseOfBiContractive p w hp h := by
  obtain ⟨_, heQ, hed, _⟩ := cornerInverseOfBiContractive_spec p w hp h
  exact denominator_inverse_eq_of_corner_inverse p w (cornerInverseOfBiContractive p w hp h)
    hp.isIdempotentElem (isUnit_denominator_of_biContractive p w hp h) heQ hed

/-- The same constructed corner inverse certifies E as an ambient unit. -/
theorem isUnit_leftDenominator_of_biContractive (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) : IsUnit (leftDenominator p w) := by
  obtain ⟨hQe, heQ, hed, hde⟩ := cornerInverseOfBiContractive_spec p w hp h
  exact ⟨leftDenominatorUnitOfCornerInverse p w (cornerInverseOfBiContractive p w hp h)
    hp.isIdempotentElem hQe heQ hde hed, rfl⟩

/-- Automatic left defect sandwich with the explicitly constructed corner
inverse, on the same bi-contractive chart as the existing contraction result. -/
theorem transform_left_defect_of_biContractive (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) :
    let e := cornerInverseOfBiContractive p w hp h
    let s := transform p w (isUnit_denominator_of_biContractive p w hp h)
    1 - s * star s = (p - component10 p w * e - e) *
      (fundamental p - w * fundamental p * star w) * star (p - component10 p w * e - e) := by
  dsimp only
  obtain ⟨_, heQ, hed, _⟩ := cornerInverseOfBiContractive_spec p w hp h
  have hinv := leftDenominator_inverse_eq_of_corner_inverse p w
    (cornerInverseOfBiContractive p w hp h) hp.isIdempotentElem
    (isUnit_leftDenominator_of_biContractive p w hp h) heQ hed
  simpa only [hinv] using transform_left_defect p w hp
    (isUnit_denominator_of_biContractive p w hp h)
    (isUnit_leftDenominator_of_biContractive p w hp h)

end CStar
end

end InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
