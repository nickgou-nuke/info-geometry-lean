/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.HomogeneousQuasiPeirce
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Star.Basic

set_option autoImplicit false

/-!
# Mixed Peirce projectors from an ordinary inverse

For idempotents `P,Q` and a two-sided inverse `H` of `D = 1-(P-Q)^2`,
`P*H*Q` is the projection onto the range of `P` along the kernel of `Q`.
All ring statements preserve the noncommutative order. The endomorphism
specialization uses native submodules and Mathlib's canonical projection.
This file is a new reconstruction; its historical source hash is not reused.
-/

namespace InfoGeometry.Algebraic.MixedPeirceProjectors

variable {A : Type*} [Ring A]

/-- The ordered mixed projection; its properties require the hypotheses below. -/
def mixedProjector (P Q H : A) : A := P * H * Q

/-- The complementary ordered formula. -/
def mixedComplement (P Q H : A) : A := (1 - Q) * H * (1 - P)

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
  rw [denominator_eq hP hQ hD]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hP]
  abel

theorem denominator_mul_left (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : D * P = P * Q * P := by
  rw [denominator_eq hP hQ hD]
  noncomm_ring [hP]

theorem right_mul_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : Q * D = Q * P * Q := by
  rw [denominator_eq hP hQ hD]
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, hQ]
  abel

theorem denominator_mul_right (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : D * Q = Q * P * Q := by
  rw [denominator_eq hP hQ hD]
  noncomm_ring [hQ]

theorem left_commutes_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : P * D = D * P := by
  rw [left_mul_denominator hP hQ hD, denominator_mul_left hP hQ hD]

theorem right_commutes_denominator (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) : Q * D = D * Q := by
  rw [right_mul_denominator hP hQ hD, denominator_mul_right hP hQ hD]

private theorem inverse_commutes {X : A} (hXD : X * D = D * X)
    (hHD : H * D = 1) (hDH : D * H = 1) : X * H = H * X := by
  calc
    X * H = (H * D) * (X * H) := by rw [hHD, one_mul]
    _ = H * (D * X) * H := by noncomm_ring
    _ = H * (X * D) * H := by rw [← hXD]
    _ = H * X * (D * H) := by noncomm_ring
    _ = H * X := by rw [hDH, mul_one]

theorem left_commutes_inverse (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : P * H = H * P :=
  inverse_commutes (left_commutes_denominator hP hQ hD) hHD hDH

theorem right_commutes_inverse (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : Q * H = H * Q :=
  inverse_commutes (right_commutes_denominator hP hQ hD) hHD hDH

theorem left_mul_mixedProjector (hP : P * P = P) :
    P * mixedProjector P Q H = mixedProjector P Q H := by
  simp only [mixedProjector, ← mul_assoc, hP]

theorem mixedProjector_mul_right (hQ : Q * Q = Q) :
    mixedProjector P Q H * Q = mixedProjector P Q H := by
  simp only [mixedProjector, mul_assoc, hQ]

theorem mixedProjector_mul_left (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : mixedProjector P Q H * P = P := by
  calc
    mixedProjector P Q H * P = H * (P * Q * P) := by
      unfold mixedProjector
      rw [left_commutes_inverse hP hQ hD hHD hDH]
      simp only [mul_assoc]
    _ = H * (D * P) := by rw [denominator_mul_left hP hQ hD]
    _ = P := by rw [← mul_assoc, hHD, one_mul]

theorem right_mul_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : Q * mixedProjector P Q H = Q := by
  calc
    Q * mixedProjector P Q H = (Q * P) * (H * Q) := by
      unfold mixedProjector
      noncomm_ring
    _ = (Q * P) * (Q * H) := by
      rw [← right_commutes_inverse hP hQ hD hHD hDH]
    _ = (Q * P * Q) * H := by noncomm_ring
    _ = (Q * D) * H := by rw [right_mul_denominator hP hQ hD]
    _ = Q := by rw [mul_assoc, hDH, mul_one]

theorem mixedProjector_idempotent (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    mixedProjector P Q H * mixedProjector P Q H = mixedProjector P Q H := by
  calc
    mixedProjector P Q H * mixedProjector P Q H =
        (mixedProjector P Q H * P) * H * Q := by
      unfold mixedProjector
      noncomm_ring
    _ = mixedProjector P Q H := by
      rw [mixedProjector_mul_left hP hQ hD hHD hDH]
      rfl

theorem mixedProjector_add_mixedComplement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : mixedProjector P Q H + mixedComplement P Q H = 1 := by
  have hPH := left_commutes_inverse hP hQ hD hHD hDH
  have hQH := right_commutes_inverse hP hQ hD hHD hDH
  calc
    mixedProjector P Q H + mixedComplement P Q H =
        H * (1 - P - Q + P * Q + Q * P) := by
      unfold mixedProjector mixedComplement
      noncomm_ring [hPH, hQH]
    _ = H * D := by rw [denominator_eq hP hQ hD]
    _ = 1 := hHD

theorem mixedComplement_eq_one_sub (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : mixedComplement P Q H = 1 - mixedProjector P Q H := by
  apply (eq_sub_iff_add_eq).2
  rw [add_comm]
  exact mixedProjector_add_mixedComplement hP hQ hD hHD hDH

theorem mixedComplement_idempotent (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    mixedComplement P Q H * mixedComplement P Q H = mixedComplement P Q H := by
  rw [mixedComplement_eq_one_sub hP hQ hD hHD hDH]
  noncomm_ring [mixedProjector_idempotent hP hQ hD hHD hDH]

theorem mixedProjector_mul_mixedComplement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : mixedProjector P Q H * mixedComplement P Q H = 0 := by
  rw [mixedComplement_eq_one_sub hP hQ hD hHD hDH]
  noncomm_ring [mixedProjector_idempotent hP hQ hD hHD hDH]

theorem mixedComplement_mul_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : mixedComplement P Q H * mixedProjector P Q H = 0 := by
  rw [mixedComplement_eq_one_sub hP hQ hD hHD hDH]
  noncomm_ring [mixedProjector_idempotent hP hQ hD hHD hDH]

/-- The full ordered-pair reversal defect is an inverse-weighted commutator. -/
theorem mixedProjector_sub_swap (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    mixedProjector P Q H - mixedProjector Q P H = H * (P * Q - Q * P) := by
  unfold mixedProjector
  rw [left_commutes_inverse hP hQ hD hHD hDH,
    right_commutes_inverse hP hQ hD hHD hDH]
  noncomm_ring

/-- Equality of the ordered mixed projections forces equality of the input cuts. -/
theorem mixedProjector_eq_swap_iff (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    mixedProjector P Q H = mixedProjector Q P H ↔ P = Q := by
  constructor
  · intro h
    have hp : P = mixedProjector P Q H := by
      calc
        P = mixedProjector P Q H * P :=
          (mixedProjector_mul_left hP hQ hD hHD hDH).symm
        _ = mixedProjector Q P H * P := by rw [h]
        _ = mixedProjector Q P H := mixedProjector_mul_right hP
        _ = mixedProjector P Q H := h.symm
    have hq : Q = mixedProjector P Q H := by
      calc
        Q = Q * mixedProjector P Q H :=
          (right_mul_mixedProjector hP hQ hD hHD hDH).symm
        _ = Q * mixedProjector Q P H := by rw [h]
        _ = mixedProjector Q P H := left_mul_mixedProjector hQ
        _ = mixedProjector P Q H := h.symm
    exact hp.trans hq.symm
  · rintro rfl
    rfl

section Star

variable [StarRing A]

theorem denominator_star (hD : D = 1 - (P - Q) * (P - Q))
    (hP : star P = P) (hQ : star Q = Q) : star D = D := by
  rw [hD]
  simp only [star_sub, star_one, star_mul, hP, hQ]

theorem inverse_star (hD : star D = D) (hHD : H * D = 1) : star H = H := by
  have hright : D * star H = 1 := by
    have h := congrArg star hHD
    simpa only [star_mul, hD, star_one] using h
  calc
    star H = (H * D) * star H := by rw [hHD, one_mul]
    _ = H * (D * star H) := mul_assoc _ _ _
    _ = H := by rw [hright, mul_one]

theorem star_mixedProjector (hD : D = 1 - (P - Q) * (P - Q))
    (hP : star P = P) (hQ : star Q = Q) (hHD : H * D = 1) :
    star (mixedProjector P Q H) = mixedProjector Q P H := by
  simp only [mixedProjector, star_mul, hP, hQ,
    inverse_star (denominator_star hD hP hQ) hHD, mul_assoc]

theorem star_mixedComplement (hD : D = 1 - (P - Q) * (P - Q))
    (hP : star P = P) (hQ : star Q = Q) (hHD : H * D = 1) :
    star (mixedComplement P Q H) = mixedComplement Q P H := by
  simp only [mixedComplement, star_mul, star_sub, star_one, hP, hQ,
    inverse_star (denominator_star hD hP hQ) hHD, mul_assoc]

end Star

section ScalarBridge

variable {R : Type*} [CommRing R] [Algebra R A]

theorem mixedProjector_quasiIdempotent (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    HomogeneousQuasiPeirce.QuasiIdempotent (1 : R) (mixedProjector P Q H) := by
  simpa only [HomogeneousQuasiPeirce.QuasiIdempotent, one_smul] using
    mixedProjector_idempotent hP hQ hD hHD hDH

theorem mixedProjector_grading_sq (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    HomogeneousQuasiPeirce.homogeneousGrading (1 : R) (mixedProjector P Q H) *
      HomogeneousQuasiPeirce.homogeneousGrading (1 : R) (mixedProjector P Q H) = 1 := by
  simpa using HomogeneousQuasiPeirce.grading_sq
    (mixedProjector_quasiIdempotent (R := R) hP hQ hD hHD hDH)

end ScalarBridge

section Endomorphisms

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable {P Q D H : Module.End R V}

theorem mixedProjector_isProj (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    LinearMap.IsProj (LinearMap.range P) (mixedProjector P Q H) := by
  constructor
  · intro x
    exact ⟨H (Q x), rfl⟩
  · rintro x ⟨y, rfl⟩
    exact congrArg (fun T : Module.End R V => T y)
      (mixedProjector_mul_left hP hQ hD hHD hDH)

theorem range_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : LinearMap.range (mixedProjector P Q H) = LinearMap.range P :=
  (mixedProjector_isProj hP hQ hD hHD hDH).range

theorem ker_mixedProjector (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : LinearMap.ker (mixedProjector P Q H) = LinearMap.ker Q := by
  ext x
  change mixedProjector P Q H x = 0 ↔ Q x = 0
  constructor
  · intro hx
    calc
      Q x = (Q * mixedProjector P Q H) x :=
        congrArg (fun T : Module.End R V => T x)
          (right_mul_mixedProjector hP hQ hD hHD hDH).symm
      _ = Q (mixedProjector P Q H x) := rfl
      _ = 0 := by rw [hx, map_zero]
  · intro hx
    simp only [mixedProjector, Module.End.mul_apply, hx, map_zero]

theorem ker_mixedProjector_eq_range_complement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    LinearMap.ker (mixedProjector P Q H) = LinearMap.range (1 - Q) := by
  rw [ker_mixedProjector hP hQ hD hHD hDH]
  exact LinearMap.IsIdempotentElem.ker_eq_range_one_sub (show IsIdempotentElem Q from hQ)

theorem isCompl_range_ker (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : IsCompl (LinearMap.range P) (LinearMap.ker Q) := by
  rw [← ker_mixedProjector hP hQ hD hHD hDH]
  exact (mixedProjector_isProj hP hQ hD hHD hDH).isCompl

theorem isCompl_range_range_complement (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) : IsCompl (LinearMap.range P) (LinearMap.range (1 - Q)) := by
  rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub (show IsIdempotentElem Q from hQ)]
  exact isCompl_range_ker hP hQ hD hHD hDH

theorem mixedProjector_eq_projection (hP : P * P = P) (hQ : Q * Q = Q)
    (hD : D = 1 - (P - Q) * (P - Q)) (hHD : H * D = 1)
    (hDH : D * H = 1) :
    mixedProjector P Q H = (LinearMap.range P).projection (LinearMap.ker Q)
      (isCompl_range_ker hP hQ hD hHD hDH) := by
  have hL : IsIdempotentElem (mixedProjector P Q H) :=
    mixedProjector_idempotent hP hQ hD hHD hDH
  simpa only [range_mixedProjector hP hQ hD hHD hDH,
    ker_mixedProjector hP hQ hD hHD hDH] using LinearMap.IsIdempotentElem.eq_projection hL

end Endomorphisms

end InfoGeometry.Algebraic.MixedPeirceProjectors
