/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.HomogeneousQuasiPeirce
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.NoncommRing

/-!
# Mixed Peirce projectors from an ordinary transition inverse

For two idempotents `P` and `Q` in an associative unital ring, let
`D = 1 - (P - Q) * (P - Q)`. An explicit two-sided inverse `H` of `D`
constructs the ordered mixed projection `P * H * Q` and its complement.

The ring arguments do not assume that `P` and `Q` commute. On native
`Module.End`, the map is the canonical projection onto `range P` along
`ker Q`. Reversing self-adjoint inputs gives the adjoint mixed projection;
the mixed projection itself need not be self-adjoint.
-/

namespace InfoGeometry.Algebraic.MixedPeirceProjectors

variable {A : Type*} [Ring A]

/-- The mixed projection for the ordered pair `(P,Q)` and inverse witness `H`. -/
def mixedProjector (P Q H : A) : A := P * H * Q

/-- The complementary mixed projection, with the reversed complement order. -/
def mixedComplement (P Q H : A) : A := (1 - Q) * H * (1 - P)

section RingIdentities

variable {P Q D H : A}

theorem denominator_eq (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) :
    D = 1 - P - Q + P * Q + Q * P := by
  rw [hD]
  noncomm_ring [hP, hQ]

theorem denominator_eq_swap (hD : D = 1 - (P - Q) * (P - Q)) :
    D = 1 - (Q - P) * (Q - P) := by
  rw [hD]
  noncomm_ring

theorem left_mul_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : P * D = P * Q * P := by
  have hPPQ : P * (P * Q) = P * Q := by rw [← mul_assoc, hP]
  rw [denominator_eq hP hQ hD]
  noncomm_ring [hP, hPPQ]

theorem denominator_mul_left (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : D * P = P * Q * P := by
  rw [denominator_eq hP hQ hD]
  noncomm_ring [hP]

theorem right_mul_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : Q * D = Q * P * Q :=
  left_mul_denominator hQ hP (denominator_eq_swap hD)

theorem denominator_mul_right (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : D * Q = Q * P * Q :=
  denominator_mul_left hQ hP (denominator_eq_swap hD)

theorem left_commutes_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : P * D = D * P :=
  (left_mul_denominator hP hQ hD).trans (denominator_mul_left hP hQ hD).symm

theorem right_commutes_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : Q * D = D * Q :=
  (right_mul_denominator hP hQ hD).trans (denominator_mul_right hP hQ hD).symm

private theorem inverse_commutes {X : A} (hXD : X * D = D * X)
    (hHD : H * D = 1) (hDH : D * H = 1) : X * H = H * X := by
  calc
    X * H = 1 * (X * H) := (one_mul _).symm
    _ = (H * D) * (X * H) := by rw [hHD]
    _ = H * ((D * X) * H) := by simp only [mul_assoc]
    _ = H * ((X * D) * H) := by rw [hXD]
    _ = H * (X * (D * H)) := by simp only [mul_assoc]
    _ = H * X := by rw [hDH, mul_one]

theorem left_commutes_inverse (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) : P * H = H * P :=
  inverse_commutes (left_commutes_denominator hP hQ hD) hHD hDH

theorem right_commutes_inverse (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) : Q * H = H * Q :=
  inverse_commutes (right_commutes_denominator hP hQ hD) hHD hDH

theorem left_mul_mixedProjector (hP : P * P = P) :
    P * mixedProjector P Q H = mixedProjector P Q H := by
  simp only [mixedProjector, ← mul_assoc, hP]

theorem mixedProjector_mul_right (hQ : Q * Q = Q) :
    mixedProjector P Q H * Q = mixedProjector P Q H := by
  simp only [mixedProjector, mul_assoc, hQ]

theorem mixedProjector_mul_left (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedProjector P Q H * P = P := by
  have hPH := left_commutes_inverse hP hQ hD hHD hDH
  change P * H * Q * P = P
  calc
    P * H * Q * P = H * (P * Q * P) := by rw [hPH]; simp only [mul_assoc]
    _ = H * (D * P) := by rw [denominator_mul_left hP hQ hD]
    _ = P := by rw [← mul_assoc, hHD, one_mul]

theorem right_mul_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    Q * mixedProjector P Q H = Q := by
  have hQH := right_commutes_inverse hP hQ hD hHD hDH
  change Q * (P * H * Q) = Q
  calc
    Q * (P * H * Q) = (Q * P) * (H * Q) := by simp only [mul_assoc]
    _ = (Q * P) * (Q * H) := by rw [hQH]
    _ = (Q * P * Q) * H := (mul_assoc _ _ _).symm
    _ = (Q * D) * H := by rw [right_mul_denominator hP hQ hD]
    _ = Q := by rw [mul_assoc, hDH, mul_one]

theorem mixedProjector_idempotent (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedProjector P Q H * mixedProjector P Q H = mixedProjector P Q H := by
  calc
    mixedProjector P Q H * mixedProjector P Q H =
        (mixedProjector P Q H * P) * H * Q := by
      simp only [mixedProjector, mul_assoc]
    _ = P * H * Q := by rw [mixedProjector_mul_left hP hQ hD hHD hDH]
    _ = mixedProjector P Q H := rfl

theorem mixedProjector_add_mixedComplement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedProjector P Q H + mixedComplement P Q H = 1 := by
  have hPH := left_commutes_inverse hP hQ hD hHD hDH
  have hQH := right_commutes_inverse hP hQ hD hHD hDH
  have hCQH : (1 - Q) * H = H * (1 - Q) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, hQH]
  have hsum : P * Q + (1 - Q) * (1 - P) = D := by
    rw [denominator_eq hP hQ hD]
    noncomm_ring
  calc
    mixedProjector P Q H + mixedComplement P Q H =
        H * (P * Q) + H * ((1 - Q) * (1 - P)) := by
      simp only [mixedProjector, mixedComplement, hPH, hCQH, mul_assoc]
    _ = H * (P * Q + (1 - Q) * (1 - P)) := (mul_add _ _ _).symm
    _ = 1 := by rw [hsum, hHD]

theorem mixedComplement_eq_one_sub (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedComplement P Q H = 1 - mixedProjector P Q H := by
  apply (eq_sub_iff_add_eq).2
  simpa only [add_comm] using mixedProjector_add_mixedComplement hP hQ hD hHD hDH

theorem mixedComplement_idempotent (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedComplement P Q H * mixedComplement P Q H = mixedComplement P Q H := by
  rw [mixedComplement_eq_one_sub hP hQ hD hHD hDH]
  noncomm_ring [mixedProjector_idempotent hP hQ hD hHD hDH]

theorem mixedProjector_mul_mixedComplement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedProjector P Q H * mixedComplement P Q H = 0 := by
  rw [mixedComplement_eq_one_sub hP hQ hD hHD hDH, mul_sub, mul_one,
    mixedProjector_idempotent hP hQ hD hHD hDH, sub_self]

theorem mixedComplement_mul_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedComplement P Q H * mixedProjector P Q H = 0 := by
  rw [mixedComplement_eq_one_sub hP hQ hD hHD hDH, sub_mul, one_mul,
    mixedProjector_idempotent hP hQ hD hHD hDH, sub_self]

end RingIdentities

section Star

variable [StarRing A] {P Q D H : A}

theorem denominator_star (hPs : star P = P) (hQs : star Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : star D = D := by
  rw [hD]
  simp only [star_sub, star_one, star_mul, hPs, hQs]

/-- For a self-adjoint denominator, a left inverse is already self-adjoint. -/
theorem inverse_star (hDs : star D = D) (hHD : H * D = 1) : star H = H := by
  have hDHs : D * star H = 1 := by
    simpa only [star_mul, hDs, star_one] using congrArg star hHD
  calc
    star H = 1 * star H := (one_mul _).symm
    _ = (H * D) * star H := by rw [hHD]
    _ = H * (D * star H) := mul_assoc _ _ _
    _ = H := by rw [hDHs, mul_one]

theorem star_mixedProjector (hPs : star P = P) (hQs : star Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1) :
    star (mixedProjector P Q H) = mixedProjector Q P H := by
  have hHs := inverse_star (denominator_star hPs hQs hD) hHD
  simp only [mixedProjector, star_mul, hPs, hQs, hHs, mul_assoc]

theorem star_mixedComplement (hPs : star P = P) (hQs : star Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1) :
    star (mixedComplement P Q H) = mixedComplement Q P H := by
  have hHs := inverse_star (denominator_star hPs hQs hD) hHD
  simp only [mixedComplement, star_mul, star_sub, star_one, hPs, hQs, hHs, mul_assoc]

end Star

section Endomorphisms

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable {P Q D H : Module.End R V}

theorem mixedProjector_isProj (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    LinearMap.IsProj (LinearMap.range P) (mixedProjector P Q H) := by
  refine ⟨?_, ?_⟩
  · intro x
    refine ⟨mixedProjector P Q H x, ?_⟩
    simpa only [Module.End.mul_apply] using
      DFunLike.congr_fun (left_mul_mixedProjector (Q := Q) (H := H) hP) x
  · intro x hx
    obtain ⟨y, rfl⟩ := hx
    simpa only [Module.End.mul_apply] using
      DFunLike.congr_fun (mixedProjector_mul_left hP hQ hD hHD hDH) y

theorem range_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    LinearMap.range (mixedProjector P Q H) = LinearMap.range P :=
  (mixedProjector_isProj hP hQ hD hHD hDH).range

theorem ker_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    LinearMap.ker (mixedProjector P Q H) = LinearMap.ker Q := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    have h := DFunLike.congr_fun (right_mul_mixedProjector hP hQ hD hHD hDH) x
    simpa only [Module.End.mul_apply, hx, map_zero] using h.symm
  · intro hx
    have h := DFunLike.congr_fun (mixedProjector_mul_right (P := P) (H := H) hQ) x
    simpa only [Module.End.mul_apply, hx, map_zero] using h.symm

theorem ker_mixedProjector_eq_range_complement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    LinearMap.ker (mixedProjector P Q H) = LinearMap.range (1 - Q) := by
  rw [ker_mixedProjector hP hQ hD hHD hDH]
  exact LinearMap.IsIdempotentElem.ker_eq_range_one_sub hQ

theorem isCompl_range_ker (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    IsCompl (LinearMap.range P) (LinearMap.ker Q) := by
  have h := (mixedProjector_isProj hP hQ hD hHD hDH).isCompl
  rwa [ker_mixedProjector hP hQ hD hHD hDH] at h

theorem isCompl_range_range_complement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    IsCompl (LinearMap.range P) (LinearMap.range (1 - Q)) := by
  rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hQ]
  exact isCompl_range_ker hP hQ hD hHD hDH

theorem mixedProjector_eq_projection (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    mixedProjector P Q H =
      (LinearMap.range P).projection (LinearMap.ker Q)
        (isCompl_range_ker hP hQ hD hHD hDH) := by
  have hL : IsIdempotentElem (mixedProjector P Q H) :=
    mixedProjector_idempotent hP hQ hD hHD hDH
  simpa only [range_mixedProjector hP hQ hD hHD hDH,
    ker_mixedProjector hP hQ hD hHD hDH] using LinearMap.IsIdempotentElem.eq_projection hL

end Endomorphisms

section HomogeneousBridge

variable {R : Type*} [CommRing R] [Algebra R A] {P Q D H : A}

theorem mixedProjector_quasiIdempotent (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    HomogeneousQuasiPeirce.QuasiIdempotent (mixedProjector P Q H) (1 : R) := by
  unfold HomogeneousQuasiPeirce.QuasiIdempotent
  simpa only [one_smul] using mixedProjector_idempotent hP hQ hD hHD hDH

theorem mixedProjector_grading_sq (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q))
    (hHD : H * D = 1) (hDH : D * H = 1) :
    HomogeneousQuasiPeirce.homogeneousGrading (mixedProjector P Q H) (1 : R) *
        HomogeneousQuasiPeirce.homogeneousGrading (mixedProjector P Q H) (1 : R) = 1 := by
  simpa only [one_mul, one_smul] using
    HomogeneousQuasiPeirce.grading_sq
      (mixedProjector_quasiIdempotent (R := R) hP hQ hD hHD hDH)

end HomogeneousBridge

end InfoGeometry.Algebraic.MixedPeirceProjectors
