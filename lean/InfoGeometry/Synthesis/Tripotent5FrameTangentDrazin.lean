/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.FiveGradedIwasawaNilpotency
import InfoGeometry.Algebra.LinearInvolutionProjectors

set_option autoImplicit false

namespace InfoGeometry.Tripotent5FrameDynamics

section RingAdjointDrazin

variable {R : Type*} [Ring R]

private lemma mul_nat_left (a b : R) (n : ℕ) [n.AtLeastTwo] :
    a * (OfNat.ofNat n * b) = OfNat.ofNat n * (a * b) := by
  rw [← Nat.cast_ofNat (R := R), ← mul_assoc, (Nat.cast_comm (OfNat.ofNat n) a).symm, mul_assoc]

/-- Adjoint commutator `ad_T(X) = [T, X] = T X - X T`. -/
def ad (T X : R) : R := T * X - X * T

/-- Integer-scaled Drazin/group inverse `D₄(X) = 4 [T, X] + 3 T [T, X] T`
    (so `(ad_T)^D = (1/4) • D₄` in any `ℚ`-algebra). -/
def adDrazin4 (T X : R) : R := 4 * ad T X + 3 * (T * ad T X * T)

/-- Integer-scaled tangent projector `4 Π_tan(X) = 4 (T² X + X T²) - 2 T X T - 6 T² X T²`. -/
def tanProj4 (T X : R) : R :=
  4 * (T * T * X + X * T * T) - 2 * (T * X * T) - 6 * (T * T * X * T * T)

/-- `ad_T` commutes with `D₄` for any `T`. -/
lemma ad_comm_adDrazin4 (T X : R) : ad T (adDrazin4 T X) = adDrazin4 T (ad T X) := by
  dsimp [adDrazin4, ad]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  noncomm_ring

/-- Exact cubic contraction `ad_T³(X) = ad_T(X) - 3 T ad_T(X) T` for any tripotent `T³ = T`. -/
theorem ad_cube_eq (T X : R) (hT : T * T * T = T) :
    ad T (ad T (ad T X)) = ad T X - 3 * (T * ad T X * T) := by
  calc ad T (ad T (ad T X))
      = (T * T * T) * X - X * (T * T * T) - 3 * (T * (T * X - X * T) * T) := by
          dsimp [ad]
          simp only [mul_sub, sub_mul, mul_assoc]
          noncomm_ring
    _ = ad T X - 3 * (T * ad T X * T) := by rw [hT]; dsimp [ad]

/-- Exact 5-grading minimal polynomial `ad_T⁵ - 5 ad_T³ + 4 ad_T = 0` for `T³ = T`. -/
theorem ad_five_grading_poly (T X : R) (hT : T * T * T = T) :
    ad T (ad T (ad T (ad T (ad T X)))) - 5 * ad T (ad T (ad T X)) + 4 * ad T X = 0 := by
  have h1 := ad_cube_eq T X hT
  have h2 := ad_cube_eq T (ad T (ad T X)) hT
  have hsq : T * T * ad T X * T * T = -(T * ad T X * T) := by
    calc T * T * ad T X * T * T
        = (T * T * T) * X * (T * T) - (T * T) * X * (T * T * T) := by
            dsimp [ad]; noncomm_ring
      _ = -(T * ad T X * T) := by rw [hT]; dsimp [ad]; noncomm_ring
  have h3 : T * ad T (ad T (ad T X)) * T = 4 * (T * ad T X * T) := by
    rw [h1]
    calc T * (ad T X - 3 * (T * ad T X * T)) * T
        = T * ad T X * T - 3 * (T * T * ad T X * T * T) := by
            simp only [mul_sub, sub_mul]
            rw [mul_nat_left]
            simp only [mul_assoc]
      _ = T * ad T X * T - 3 * (-(T * ad T X * T)) := by rw [hsq]
      _ = 4 * (T * ad T X * T) := by noncomm_ring
  rw [h2, h3, h1]
  simp only [mul_sub, mul_assoc]
  noncomm_ring

/-- Drazin axiom 1 (scaled by 4): `ad_T (D₄ (ad_T X)) = 4 ad_T X`. -/
theorem ad_adDrazin4_ad (T X : R) (hT : T * T * T = T) :
    ad T (adDrazin4 T (ad T X)) = 4 * ad T X := by
  have h1 := ad_cube_eq T X hT
  have hsq : T * T * ad T X * T * T = -(T * ad T X * T) := by
    calc T * T * ad T X * T * T
        = (T * T * T) * X * (T * T) - (T * T) * X * (T * T * T) := by
            dsimp [ad]; noncomm_ring
      _ = -(T * ad T X * T) := by rw [hT]; dsimp [ad]; noncomm_ring
  have h3 : T * ad T (ad T (ad T X)) * T = 4 * (T * ad T X * T) := by
    rw [h1]
    calc T * (ad T X - 3 * (T * ad T X * T)) * T
        = T * ad T X * T - 3 * (T * T * ad T X * T * T) := by
            simp only [mul_sub, sub_mul]
            rw [mul_nat_left]
            simp only [mul_assoc]
      _ = T * ad T X * T - 3 * (-(T * ad T X * T)) := by rw [hsq]
      _ = 4 * (T * ad T X * T) := by noncomm_ring
  calc ad T (adDrazin4 T (ad T X))
      = 4 * ad T (ad T (ad T X)) + 3 * (T * ad T (ad T (ad T X)) * T) := by
          dsimp [adDrazin4, ad]
          simp only [mul_assoc]
          noncomm_ring
    _ = 4 * (ad T X - 3 * (T * ad T X * T)) + 3 * (4 * (T * ad T X * T)) := by rw [h3, h1]
    _ = 4 * ad T X := by
          simp only [mul_sub]
          noncomm_ring

/-- Drazin axiom 2 (scaled by 16): `D₄ (ad_T (D₄ X)) = 4 D₄ X`. -/
theorem adDrazin4_ad_adDrazin4 (T X : R) (hT : T * T * T = T) :
    adDrazin4 T (ad T (adDrazin4 T X)) = 4 * adDrazin4 T X := by
  have hfac : adDrazin4 T X = ad T (4 * X + 3 * (T * X * T)) := by
    dsimp [adDrazin4, ad]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    noncomm_ring
  rw [← ad_comm_adDrazin4, hfac]
  exact ad_adDrazin4_ad T (4 * X + 3 * (T * X * T)) hT

/-- `ad_T (D₄ X)` equals the explicit sandwich tangent projector `tanProj4 T X`. -/
theorem ad_adDrazin4_eq_tanProj4 (T X : R) (hT : T * T * T = T) :
    ad T (adDrazin4 T X) = tanProj4 T X := by
  calc ad T (adDrazin4 T X)
      = 4 * (T * T * X + X * T * T) - 8 * (T * X * T) +
        3 * ((T * T * T) * X * T + T * X * (T * T * T) - 2 * (T * T * X * T * T)) := by
          dsimp [adDrazin4, ad]
          simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
          noncomm_ring
    _ = tanProj4 T X := by
          rw [hT]
          dsimp [tanProj4]
          simp only [mul_add, mul_sub, mul_assoc]
          noncomm_ring

/-- Every orbit velocity `V = [T, W]` satisfies the linearized tripotent equation
    `T² V + T V T + V T² = V`. -/
theorem tangent_of_ad (T W : R) (hT : T * T * T = T) :
    let V := ad T W
    T * T * V + T * V * T + V * T * T = V := by
  intro V
  calc T * T * V + T * V * T + V * T * T
      = (T * T * T) * W - W * (T * T * T) := by dsimp [V, ad]; noncomm_ring
    _ = V := by rw [hT]; dsimp [V, ad]

/-- Converse: every linearized tripotent tangent vector `V` is fixed by `tanProj4`,
    giving the explicit horizontal lift `4 V = [T, D₄(V)]`. -/
theorem tanProj4_eq_of_tangent (T V : R) (hT : T * T * T = T)
    (hV : T * T * V + T * V * T + V * T * T = V) :
    tanProj4 T V = 4 * V := by
  have hmid : T * T * V * T * T = -(T * V * T) := by
    have h := congrArg (fun Z => T * Z * T) hV
    have h' : T * V * T + T * T * V * T * T + T * V * T = T * V * T := by
      calc T * V * T + T * T * V * T * T + T * V * T
          = (T * T * T) * V * T + T * T * V * T * T + T * V * (T * T * T) := by rw [hT]
        _ = T * (T * T * V + T * V * T + V * T * T) * T := by noncomm_ring
        _ = T * V * T := h
    calc T * T * V * T * T
        = (T * V * T + T * T * V * T * T + T * V * T) - 2 * (T * V * T) := by noncomm_ring
      _ = T * V * T - 2 * (T * V * T) := by rw [h']
      _ = -(T * V * T) := by noncomm_ring
  calc tanProj4 T V
      = 4 * (T * T * V + V * T * T) - 2 * (T * V * T) - 6 * (T * T * V * T * T) := rfl
    _ = 4 * (T * T * V + V * T * T) - 2 * (T * V * T) - 6 * (-(T * V * T)) := by rw [hmid]
    _ = 4 * (T * T * V + T * V * T + V * T * T) := by noncomm_ring
    _ = 4 * V := by rw [hV]

end RingAdjointDrazin

section SandwichProjectors

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

variable {R : Type*} [Ring R]

private lemma two_mul_comm (x : R) : (2 : R) * x = x * 2 := by
  rw [two_mul, mul_two]

private lemma invOf_two_mul_comm [Invertible (2 : R)] (x : R) :
    ⅟(2 : R) * x = x * ⅟(2 : R) := by
  calc ⅟(2 : R) * x
      = ⅟(2 : R) * (x * ((2 : R) * ⅟(2 : R))) := by rw [mul_invOf_self, mul_one]
    _ = ⅟(2 : R) * ((x * (2 : R)) * ⅟(2 : R)) := by rw [mul_assoc x 2 (⅟(2 : R))]
    _ = ⅟(2 : R) * (((2 : R) * x) * ⅟(2 : R)) := by rw [two_mul_comm x]
    _ = (⅟(2 : R) * (2 : R)) * x * ⅟(2 : R) := by simp only [mul_assoc]
    _ = x * ⅟(2 : R) := by rw [invOf_mul_self, one_mul]

private lemma inv4_mul_four [Invertible (2 : R)] (Z : R) :
    ⅟(2 : R) * ⅟(2 : R) * (4 * Z) = Z := by
  have h4 : (4 : R) = 2 * 2 := by norm_num
  rw [h4, mul_assoc (2 : R) 2 Z, mul_assoc (⅟(2 : R)) (⅟(2 : R)),
    ← mul_assoc (⅟(2 : R)) 2, invOf_mul_self, one_mul,
    ← mul_assoc (⅟(2 : R)) 2, invOf_mul_self, one_mul]

private lemma pow4_eq_sq_ring {T : R} (hT : T * T * T = T) :
    T * T * (T * T) = T * T := by
  calc T * T * (T * T) = (T * T * T) * T := by noncomm_ring
    _ = T * T := by rw [hT]

/-- Direct sandwich projector onto the `±1` grades:
    `Π_{±1}(X) = T² X + X T² - 2 T² X T²`. -/
def sandwichProj1 (T X : R) : R :=
  T * T * X + X * T * T - 2 * (T * T * X * T * T)

/-- Direct sandwich projector onto the `±2` grades:
    `Π_{±2}(X) = (1/2) (T² X T² - T X T)`. -/
def sandwichProj2 [Invertible (2 : R)] (T X : R) : R :=
  ⅟(2 : R) * (T * T * X * T * T - T * X * T)

private lemma mul_sandwichProj1_left {T X : R} (hT : T * T * T = T) :
    T * T * sandwichProj1 T X = T * T * X - T * T * X * T * T := by
  have hT4 := pow4_eq_sq_ring hT
  unfold sandwichProj1
  calc T * T * (T * T * X + X * T * T - 2 * (T * T * X * T * T))
      = (T * T * (T * T)) * X + T * T * X * T * T -
          (2 : R) * ((T * T * (T * T)) * X * T * T) := by
          simp only [mul_add, mul_sub, two_mul, mul_assoc]
    _ = T * T * X + T * T * X * T * T - 2 * (T * T * X * T * T) := by rw [hT4]
    _ = T * T * X - T * T * X * T * T := by noncomm_ring

private lemma sandwichProj1_mul_right {T X : R} (hT : T * T * T = T) :
    sandwichProj1 T X * T * T = X * T * T - T * T * X * T * T := by
  have hT4 : T * T * T * T = T * T := by
    simpa [mul_assoc] using pow4_eq_sq_ring hT
  unfold sandwichProj1
  calc (T * T * X + X * T * T - 2 * (T * T * X * T * T)) * T * T
      = T * T * X * T * T + X * (T * T * T * T) -
          2 * (T * T * X * (T * T * T * T)) := by
          simp only [add_mul, sub_mul, two_mul, mul_assoc]
    _ = T * T * X * T * T + X * T * T - 2 * (T * T * X * T * T) := by
          rw [hT4]
          simp only [mul_assoc]
    _ = X * T * T - T * T * X * T * T := by noncomm_ring

private lemma sq_sandwichProj1_sq {T X : R} (hT : T * T * T = T) :
    T * T * sandwichProj1 T X * T * T = 0 := by
  have hT4 : T * T * T * T = T * T := by
    simpa [mul_assoc] using pow4_eq_sq_ring hT
  calc T * T * sandwichProj1 T X * T * T
      = (T * T * sandwichProj1 T X) * T * T := by simp only [mul_assoc]
    _ = (T * T * X - T * T * X * T * T) * T * T := by rw [mul_sandwichProj1_left hT]
    _ = T * T * X * T * T - T * T * X * (T * T * T * T) := by noncomm_ring
    _ = T * T * X * T * T - T * T * X * T * T := by
          rw [hT4]
          simp only [mul_assoc]
    _ = 0 := sub_self _

private lemma mul_sandwichProj1_mid {T X : R} (hT : T * T * T = T) :
    T * sandwichProj1 T X * T = 0 := by
  unfold sandwichProj1
  calc T * (T * T * X + X * T * T - 2 * (T * T * X * T * T)) * T
      = (T * T * T) * X * T + T * X * (T * T * T) -
          2 * ((T * T * T) * X * (T * T * T)) := by
          simp only [mul_add, mul_sub, add_mul, sub_mul, two_mul, mul_assoc]
    _ = T * X * T + T * X * T - 2 * (T * X * T) := by rw [hT]
    _ = 0 := by noncomm_ring

/-- `sandwichProj1 T` is idempotent for any tripotent `T³ = T`. -/
theorem sandwichProj1_idemp (T X : R) (hT : T * T * T = T) :
    sandwichProj1 T (sandwichProj1 T X) = sandwichProj1 T X := by
  have h0 := sq_sandwichProj1_sq (T := T) (X := X) hT
  have hL := mul_sandwichProj1_left (T := T) (X := X) hT
  have hR := sandwichProj1_mul_right (T := T) (X := X) hT
  calc sandwichProj1 T (sandwichProj1 T X)
      = (T * T * sandwichProj1 T X) + (sandwichProj1 T X * T * T) -
          2 * (T * T * sandwichProj1 T X * T * T) := rfl
    _ = (T * T * X - T * T * X * T * T) + (X * T * T - T * T * X * T * T) - 2 * 0 := by
          rw [h0, hL, hR]
    _ = sandwichProj1 T X := by
          unfold sandwichProj1
          noncomm_ring

/-- `sandwichProj2 T` annihilates `sandwichProj1 T` for any tripotent `T³ = T`. -/
theorem sandwichProj2_sandwichProj1 [Invertible (2 : R)] (T X : R) (hT : T * T * T = T) :
    sandwichProj2 T (sandwichProj1 T X) = 0 := by
  unfold sandwichProj2
  rw [sq_sandwichProj1_sq hT, mul_sandwichProj1_mid hT, sub_self, mul_zero]

/-- `sandwichProj2 T` is idempotent for any tripotent `T³ = T`. -/
theorem sandwichProj2_idemp [Invertible (2 : R)] (T X : R) (hT : T * T * T = T) :
    sandwichProj2 T (sandwichProj2 T X) = sandwichProj2 T X := by
  have hT4 : T * T * T * T = T * T := by
    simpa [mul_assoc] using pow4_eq_sq_ring hT
  set Y : R := T * T * X * T * T - T * X * T
  have hsq : T * T * Y * T * T = Y := by
    dsimp [Y]
    calc T * T * (T * T * X * T * T - T * X * T) * T * T
        = (T * T * T * T) * X * (T * T * T * T) - (T * T * T) * X * (T * T * T) := by
            noncomm_ring
      _ = T * T * X * T * T - T * X * T := by
            rw [hT4, hT]
            simp only [mul_assoc]
  have hmid : T * Y * T = -Y := by
    dsimp [Y]
    calc T * (T * T * X * T * T - T * X * T) * T
        = (T * T * T) * X * (T * T * T) - T * T * X * T * T := by noncomm_ring
      _ = T * X * T - T * T * X * T * T := by rw [hT]
      _ = -(T * T * X * T * T - T * X * T) := by noncomm_ring
  unfold sandwichProj2
  change ⅟(2 : R) * (T * T * (⅟(2 : R) * Y) * T * T - T * (⅟(2 : R) * Y) * T) = ⅟(2 : R) * Y
  calc ⅟(2 : R) * (T * T * (⅟(2 : R) * Y) * T * T - T * (⅟(2 : R) * Y) * T)
      = ⅟(2 : R) * (⅟(2 : R) * (T * T * Y * T * T) - ⅟(2 : R) * (T * Y * T)) := by
          congr 1
          congr 1
          · rw [← mul_assoc (T * T), ← invOf_two_mul_comm (T * T)]
            simp only [mul_assoc]
          · rw [← mul_assoc T, ← invOf_two_mul_comm T]
            simp only [mul_assoc]
    _ = ⅟(2 : R) * (⅟(2 : R) * (Y - (-Y))) := by
          rw [hsq, hmid, ← mul_sub]
    _ = ⅟(2 : R) * ((⅟(2 : R) * (2 : R)) * Y) := by
          congr 1
          rw [sub_neg_eq_add, ← two_mul, mul_assoc]
    _ = ⅟(2 : R) * Y := by rw [invOf_mul_self, one_mul]

/-- `sandwichProj1 T` annihilates `sandwichProj2 T` for any tripotent `T³ = T`. -/
theorem sandwichProj1_sandwichProj2 [Invertible (2 : R)] (T X : R) (hT : T * T * T = T) :
    sandwichProj1 T (sandwichProj2 T X) = 0 := by
  have hT4 : T * T * T * T = T * T := by
    simpa [mul_assoc] using pow4_eq_sq_ring hT
  set Y : R := T * T * X * T * T - T * X * T
  have hL : T * T * Y = Y := by
    dsimp [Y]
    calc T * T * (T * T * X * T * T - T * X * T)
        = (T * T * T * T) * X * T * T - (T * T * T) * X * T := by noncomm_ring
      _ = T * T * X * T * T - T * X * T := by rw [hT4, hT]
  have hR : Y * T * T = Y := by
    dsimp [Y]
    calc (T * T * X * T * T - T * X * T) * T * T
        = T * T * X * (T * T * T * T) - T * X * (T * T * T) := by noncomm_ring
      _ = T * T * X * T * T - T * X * T := by
            rw [hT4, hT]
            simp only [mul_assoc]
  have h1 : T * T * (⅟(2 : R) * Y) = ⅟(2 : R) * (T * T * Y) := by
    rw [← mul_assoc (T * T), ← invOf_two_mul_comm (T * T), mul_assoc]
  have h2 : (⅟(2 : R) * Y) * T * T = ⅟(2 : R) * (Y * T * T) := by
    simp only [mul_assoc]
  have h3 : T * T * (⅟(2 : R) * Y) * T * T = ⅟(2 : R) * (T * T * Y * T * T) := by
    rw [← mul_assoc (T * T), ← invOf_two_mul_comm (T * T)]
    simp only [mul_assoc]
  unfold sandwichProj1 sandwichProj2
  change T * T * (⅟(2 : R) * Y) + (⅟(2 : R) * Y) * T * T -
      2 * (T * T * (⅟(2 : R) * Y) * T * T) = 0
  rw [h3, h1, h2, hL, hR]
  noncomm_ring

/-- `4 (Π_{±2}(X) + Π_{±1}(X)) = tanProj4 T X`. -/
theorem sandwichProj2_add_sandwichProj1_eq_tanProj4 [Invertible (2 : R)] (T X : R) :
    4 * (sandwichProj2 T X + sandwichProj1 T X) = tanProj4 T X := by
  unfold sandwichProj2 sandwichProj1 tanProj4
  have h42 : (4 : R) * ⅟(2 : R) = 2 := by
    calc (4 : R) * ⅟(2 : R) = (2 * 2) * ⅟(2 : R) := by norm_num
      _ = 2 * (2 * ⅟(2 : R)) := by rw [mul_assoc]
      _ = 2 := by rw [mul_invOf_self, mul_one]
  rw [mul_add, ← mul_assoc, h42]
  noncomm_ring

/-- `Π_{±2}(X) + Π_{±1}(X) = (1/4) tanProj4 T X`. -/
theorem sandwichProj2_add_sandwichProj1_eq_inv4_tanProj4 [Invertible (2 : R)] (T X : R) :
    sandwichProj2 T X + sandwichProj1 T X = ⅟(2 : R) * ⅟(2 : R) * tanProj4 T X := by
  rw [← sandwichProj2_add_sandwichProj1_eq_tanProj4, inv4_mul_four]

/-- Orbit tangent characterization (range vs. tangent projector):
    `V ∈ range (ad T) ↔ tanProj4 T V = 4 * V`. -/
theorem mem_range_ad_iff_tanProj4_eq [Invertible (2 : R)] (T V : R) (hT : T * T * T = T) :
    V ∈ Set.range (ad T) ↔ tanProj4 T V = 4 * V := by
  constructor
  · rintro ⟨W, rfl⟩
    exact tanProj4_eq_of_tangent T (ad T W) hT (tangent_of_ad T W hT)
  · intro htan
    refine ⟨⅟(2 : R) * ⅟(2 : R) * adDrazin4 T V, ?_⟩
    have had : ad T (⅟(2 : R) * ⅟(2 : R) * adDrazin4 T V) =
        ⅟(2 : R) * ⅟(2 : R) * ad T (adDrazin4 T V) := by
      dsimp [ad]
      rw [mul_sub]
      congr 1
      · rw [← mul_assoc T (⅟(2 : R) * ⅟(2 : R)), ← mul_assoc T (⅟(2 : R)),
          ← invOf_two_mul_comm T, mul_assoc (⅟(2 : R)) T (⅟(2 : R)),
          ← invOf_two_mul_comm T, ← mul_assoc, mul_assoc (⅟(2 : R) * ⅟(2 : R))]
      · simp only [mul_assoc]
    rw [had, ad_adDrazin4_eq_tanProj4 T V hT, htan, inv4_mul_four]

/-- Orbit tangent characterization (range vs. linearized tripotent equation):
    `V ∈ range (ad T) ↔ T² V + T V T + V T² = V`. -/
theorem mem_range_ad_iff_tangent_eq [Invertible (2 : R)] (T V : R) (hT : T * T * T = T) :
    V ∈ Set.range (ad T) ↔ T * T * V + T * V * T + V * T * T = V := by
  constructor
  · rintro ⟨W, rfl⟩
    exact tangent_of_ad T W hT
  · intro hV
    exact (mem_range_ad_iff_tanProj4_eq T V hT).2 (tanProj4_eq_of_tangent T V hT hV)

/-- Equivalence between `tanProj4 T V = 4 * V` and `T² V + T V T + V T² = V`. -/
theorem tanProj4_eq_iff_tangent_eq [Invertible (2 : R)] (T V : R) (hT : T * T * T = T) :
    tanProj4 T V = 4 * V ↔ T * T * V + T * V * T + V * T * T = V :=
  (mem_range_ad_iff_tanProj4_eq T V hT).symm.trans (mem_range_ad_iff_tangent_eq T V hT)

/-- Orbit tangent characterization in terms of the direct sandwich sum:
    `V ∈ range (ad T) ↔ Π_{±2}(V) + Π_{±1}(V) = V`. -/
theorem mem_range_ad_iff_sandwichProj_sum_eq [Invertible (2 : R)] (T V : R) (hT : T * T * T = T) :
    V ∈ Set.range (ad T) ↔ sandwichProj2 T V + sandwichProj1 T V = V := by
  rw [mem_range_ad_iff_tanProj4_eq T V hT, ← sandwichProj2_add_sandwichProj1_eq_tanProj4]
  constructor
  · intro h
    calc sandwichProj2 T V + sandwichProj1 T V
        = ⅟(2 : R) * ⅟(2 : R) * (4 * (sandwichProj2 T V + sandwichProj1 T V)) :=
            (inv4_mul_four _).symm
      _ = ⅟(2 : R) * ⅟(2 : R) * (4 * V) := by rw [h]
      _ = V := inv4_mul_four V
  · intro h
    rw [h]

private lemma tripotentFrame_J_sq (F : TripotentFrame R) :
    F.J * F.J = F.Pp + F.Pm := by
  unfold TripotentFrame.J
  calc (F.Pp - F.Pm) * (F.Pp - F.Pm)
      = F.Pp * F.Pp - F.Pp * F.Pm - F.Pm * F.Pp + F.Pm * F.Pm := by noncomm_ring
    _ = F.Pp + F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring

/-- Equivalence between `sandwichProj1 F.J` and `F.gradeP1 + F.gradeM1` for any `TripotentFrame`. -/
theorem sandwichProj1_eq_gradeP1_add_gradeM1 (F : TripotentFrame R) (X : R) :
    sandwichProj1 F.J X = F.gradeP1 X + F.gradeM1 X := by
  have hJ2 := tripotentFrame_J_sq F
  unfold sandwichProj1 TripotentFrame.gradeP1 TripotentFrame.gradeM1 TripotentFrame.P0
  have h2 : F.J * F.J * X * F.J * F.J = (F.J * F.J) * X * (F.J * F.J) := by noncomm_ring
  have hL : F.J * F.J * X = (F.J * F.J) * X := rfl
  have hR : X * F.J * F.J = X * (F.J * F.J) := by noncomm_ring
  rw [h2, hR, hJ2]
  noncomm_ring

/-- Scaled equivalence `2 (F.gradeP2 X + F.gradeM2 X) = F.J² X F.J² - F.J X F.J`
    for any `TripotentFrame` over any ring `R`. -/
theorem two_mul_gradeP2_add_gradeM2 (F : TripotentFrame R) (X : R) :
    2 * (F.gradeP2 X + F.gradeM2 X) = F.J * F.J * X * F.J * F.J - F.J * X * F.J := by
  have hJ2 := tripotentFrame_J_sq F
  have h2 : F.J * F.J * X * F.J * F.J = (F.J * F.J) * X * (F.J * F.J) := by noncomm_ring
  rw [h2, hJ2]
  unfold TripotentFrame.gradeP2 TripotentFrame.gradeM2 TripotentFrame.J
  noncomm_ring

/-- Equivalence between `sandwichProj2 F.J` and `F.gradeP2 + F.gradeM2` for any `TripotentFrame`
    when `2` is invertible in `R`. -/
theorem sandwichProj2_eq_gradeP2_add_gradeM2 [Invertible (2 : R)] (F : TripotentFrame R) (X : R) :
    sandwichProj2 F.J X = F.gradeP2 X + F.gradeM2 X := by
  unfold sandwichProj2
  rw [← two_mul_gradeP2_add_gradeM2 F X, ← mul_assoc, invOf_mul_self, one_mul]

end SandwichProjectors

section PeirceAndFiveGrading

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.FiveGradedIwasawa
open InfoGeometry.Algebra.LinearInvolutionProjectors

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Direct positive Peirce projector `P_+ = (1/2) • (T^2 + T)` from a tripotent `T^3 = T`. -/
noncomputable def peircePlus (T : A) : A := (1 / 2 : ℝ) • (T * T + T)

/-- Direct negative Peirce projector `P_- = (1/2) • (T^2 - T)` from a tripotent `T^3 = T`. -/
noncomputable def peirceMinus (T : A) : A := (1 / 2 : ℝ) • (T * T - T)

/-- Direct zero Peirce projector `P_0 = 1 - T^2` from a tripotent `T^3 = T`. -/
def peirceZero (T : A) : A := 1 - T * T

omit [Algebra ℝ A] in
private lemma pow4_eq_sq {T : A} (hT : T * T * T = T) : T * T * (T * T) = T * T := by
  calc T * T * (T * T) = (T * T * T) * T := by noncomm_ring
    _ = T * T := by rw [hT]

/-- Complete idempotence, mutual orthogonality, and completeness relations for the
    Peirce projectors `(P_+, P_0, P_-)` of any tripotent `T^3 = T`. -/
theorem peirce_relations_of_tripotent {T : A} (hT : T * T * T = T) :
    peircePlus T * peircePlus T = peircePlus T ∧
    peirceMinus T * peirceMinus T = peirceMinus T ∧
    peirceZero T * peirceZero T = peirceZero T ∧
    peircePlus T * peirceMinus T = 0 ∧
    peirceMinus T * peircePlus T = 0 ∧
    peircePlus T * peirceZero T = 0 ∧
    peirceZero T * peircePlus T = 0 ∧
    peirceMinus T * peirceZero T = 0 ∧
    peirceZero T * peirceMinus T = 0 ∧
    peircePlus T + peirceZero T + peirceMinus T = 1 ∧
    peircePlus T - peirceMinus T = T ∧
    peircePlus T + peirceMinus T = T * T := by
  have hT4 : T * T * (T * T) = T * T := pow4_eq_sq hT
  have hT3l : T * (T * T) = T := by rw [← mul_assoc, hT]
  have hhalf2 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  have hq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold peircePlus
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq]
    calc ((1 / 4 : ℝ) • ((T * T + T) * (T * T + T)))
        = (1 / 4 : ℝ) • (T * T * (T * T) + T * T * T + T * (T * T) + T * T) := by
            congr 1; noncomm_ring
      _ = (1 / 4 : ℝ) • (2 • (T * T + T)) := by
            rw [hT4, hT, hT3l]
            congr 1
            rw [two_smul]
            abel
      _ = ((1 / 4 : ℝ) * (2 : ℝ)) • (T * T + T) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]
      _ = (1 / 2 : ℝ) • (T * T + T) := by norm_num
  · unfold peirceMinus
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq]
    calc ((1 / 4 : ℝ) • ((T * T - T) * (T * T - T)))
        = (1 / 4 : ℝ) • (T * T * (T * T) - T * T * T - T * (T * T) + T * T) := by
            congr 1; noncomm_ring
      _ = (1 / 4 : ℝ) • (2 • (T * T - T)) := by
            rw [hT4, hT, hT3l]
            congr 1
            rw [two_smul]
            abel
      _ = ((1 / 4 : ℝ) * (2 : ℝ)) • (T * T - T) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]
      _ = (1 / 2 : ℝ) • (T * T - T) := by norm_num
  · unfold peirceZero
    calc (1 - T * T) * (1 - T * T)
        = 1 - 2 • (T * T) + T * T * (T * T) := by
            rw [two_smul]; noncomm_ring
      _ = 1 - T * T := by rw [hT4, two_smul]; abel
  · unfold peircePlus peirceMinus
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    calc ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((T * T + T) * (T * T - T))
        = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (T * T * (T * T) - T * T * T + T * (T * T) - T * T) := by
            congr 1; noncomm_ring
      _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (0 : A) := by
            rw [hT4, hT, hT3l]; congr 1; abel
      _ = 0 := smul_zero _
  · unfold peircePlus peirceMinus
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    calc ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • ((T * T - T) * (T * T + T))
        = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (T * T * (T * T) + T * T * T - T * (T * T) - T * T) := by
            congr 1; noncomm_ring
      _ = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (0 : A) := by
            rw [hT4, hT, hT3l]; congr 1; abel
      _ = 0 := smul_zero _
  · unfold peircePlus peirceZero
    rw [smul_mul_assoc]
    calc (1 / 2 : ℝ) • ((T * T + T) * (1 - T * T))
        = (1 / 2 : ℝ) • (T * T - T * T * (T * T) + T - T * (T * T)) := by
            congr 1; noncomm_ring
      _ = (1 / 2 : ℝ) • (0 : A) := by rw [hT4, hT3l]; congr 1; abel
      _ = 0 := smul_zero _
  · unfold peirceZero peircePlus
    rw [mul_smul_comm]
    calc (1 / 2 : ℝ) • ((1 - T * T) * (T * T + T))
        = (1 / 2 : ℝ) • (T * T + T - T * T * (T * T) - T * T * T) := by
            congr 1; noncomm_ring
      _ = (1 / 2 : ℝ) • (0 : A) := by rw [hT4, hT]; congr 1; abel
      _ = 0 := smul_zero _
  · unfold peirceMinus peirceZero
    rw [smul_mul_assoc]
    calc (1 / 2 : ℝ) • ((T * T - T) * (1 - T * T))
        = (1 / 2 : ℝ) • (T * T - T * T * (T * T) - T + T * (T * T)) := by
            congr 1; noncomm_ring
      _ = (1 / 2 : ℝ) • (0 : A) := by rw [hT4, hT3l]; congr 1; abel
      _ = 0 := smul_zero _
  · unfold peirceZero peirceMinus
    rw [mul_smul_comm]
    calc (1 / 2 : ℝ) • ((1 - T * T) * (T * T - T))
        = (1 / 2 : ℝ) • (T * T - T - T * T * (T * T) + T * T * T) := by
            congr 1; noncomm_ring
      _ = (1 / 2 : ℝ) • (0 : A) := by rw [hT4, hT]; congr 1; abel
      _ = 0 := smul_zero _
  · have hsum : peircePlus T + peirceMinus T = T * T := by
      unfold peircePlus peirceMinus
      calc (1 / 2 : ℝ) • (T * T + T) + (1 / 2 : ℝ) • (T * T - T)
          = (1 / 2 : ℝ) • ((T * T + T) + (T * T - T)) := (smul_add _ _ _).symm
        _ = (1 / 2 : ℝ) • (2 • (T * T)) := by congr 1; rw [two_smul]; abel
        _ = ((1 / 2 : ℝ) * (2 : ℝ)) • (T * T) := by
              rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]
        _ = T * T := by norm_num
    calc peircePlus T + peirceZero T + peirceMinus T
        = (peircePlus T + peirceMinus T) + peirceZero T := by abel
      _ = T * T + (1 - T * T) := by rw [hsum]; rfl
      _ = 1 := by abel
  · unfold peircePlus peirceMinus
    calc (1 / 2 : ℝ) • (T * T + T) - (1 / 2 : ℝ) • (T * T - T)
        = (1 / 2 : ℝ) • ((T * T + T) - (T * T - T)) := (smul_sub _ _ _).symm
      _ = (1 / 2 : ℝ) • (2 • T) := by congr 1; rw [two_smul]; abel
      _ = ((1 / 2 : ℝ) * (2 : ℝ)) • T := by
            rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]
      _ = T := by norm_num
  · unfold peircePlus peirceMinus
    calc (1 / 2 : ℝ) • (T * T + T) + (1 / 2 : ℝ) • (T * T - T)
        = (1 / 2 : ℝ) • ((T * T + T) + (T * T - T)) := (smul_add _ _ _).symm
      _ = (1 / 2 : ℝ) • (2 • (T * T)) := by congr 1; rw [two_smul]; abel
      _ = ((1 / 2 : ℝ) * (2 : ℝ)) • (T * T) := by
            rw [← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat, smul_smul]
      _ = T * T := by norm_num

/-- Construct a `TripotentFrame A` directly from any tripotent element `T^3 = T`. -/
noncomputable def tripotentFrameOfTripotent {T : A} (hT : T * T * T = T) : TripotentFrame A where
  Pp := peircePlus T
  Pm := peirceMinus T
  hpp := (peirce_relations_of_tripotent hT).1
  hmm := (peirce_relations_of_tripotent hT).2.1
  hpm := (peirce_relations_of_tripotent hT).2.2.2.1
  hmp := (peirce_relations_of_tripotent hT).2.2.2.2.1

lemma tripotentFrameOfTripotent_J {T : A} (hT : T * T * T = T) :
    (tripotentFrameOfTripotent hT).J = T :=
  (peirce_relations_of_tripotent hT).2.2.2.2.2.2.2.2.2.2.1

lemma tripotentFrameOfTripotent_P0 {T : A} (hT : T * T * T = T) :
    (tripotentFrameOfTripotent hT).P0 = peirceZero T := by
  unfold TripotentFrame.P0 tripotentFrameOfTripotent
  have hsum : peircePlus T + peirceMinus T = T * T :=
    (peirce_relations_of_tripotent hT).2.2.2.2.2.2.2.2.2.2.2
  calc 1 - peircePlus T - peirceMinus T
      = 1 - (peircePlus T + peirceMinus T) := by abel
    _ = 1 - T * T := by rw [hsum]
    _ = peirceZero T := rfl

/-- In any `ℝ`-algebra, `F.gradeP2 X + F.gradeM2 X = (1/2) • (F.J² X F.J² - F.J X F.J)`. -/
theorem gradeP2_add_gradeM2_eq_half_sandwich (F : TripotentFrame A) (X : A) :
    F.gradeP2 X + F.gradeM2 X =
      (1 / 2 : ℝ) • (F.J * F.J * X * F.J * F.J - F.J * X * F.J) := by
  rw [← two_mul_gradeP2_add_gradeM2 F X, two_mul, ← two_smul ℝ, smul_smul]
  norm_num

/-- In any `ℝ`-algebra with `[Invertible (2 : A)]`, `sandwichProj2 T X = (1/2) • (T² X T² - T X T)`. -/
theorem sandwichProj2_eq_smul_half [Invertible (2 : A)] (T X : A) :
    sandwichProj2 T X = (1 / 2 : ℝ) • (T * T * X * T * T - T * X * T) := by
  unfold sandwichProj2
  have h2 : (2 : A) * ((1 / 2 : ℝ) • (T * T * X * T * T - T * X * T)) =
      (2 : ℝ) • ((1 / 2 : ℝ) • (T * T * X * T * T - T * X * T)) := by
    rw [two_mul, ← two_smul ℝ]
  calc ⅟(2 : A) * (T * T * X * T * T - T * X * T)
      = ⅟(2 : A) * ((2 : ℝ) • ((1 / 2 : ℝ) • (T * T * X * T * T - T * X * T))) := by
          rw [smul_smul]; norm_num
    _ = ⅟(2 : A) * ((2 : A) * ((1 / 2 : ℝ) • (T * T * X * T * T - T * X * T))) := by
          rw [h2]
    _ = (1 / 2 : ℝ) • (T * T * X * T * T - T * X * T) := by
          rw [← mul_assoc, invOf_mul_self, one_mul]

/-- Equivalence `gradeP2 + gradeM2 = (1/2) • (T² X T² - T X T)` for `tripotentFrameOfTripotent`. -/
theorem tripotentFrameOfTripotent_gradeP2_add_gradeM2 {T : A} (hT : T * T * T = T) (X : A) :
    (tripotentFrameOfTripotent hT).gradeP2 X + (tripotentFrameOfTripotent hT).gradeM2 X =
      (1 / 2 : ℝ) • (T * T * X * T * T - T * X * T) := by
  rw [gradeP2_add_gradeM2_eq_half_sandwich, tripotentFrameOfTripotent_J hT]

/-- Equivalence `gradeP1 + gradeM1 = sandwichProj1 T` for `tripotentFrameOfTripotent`. -/
theorem tripotentFrameOfTripotent_gradeP1_add_gradeM1 {T : A} (hT : T * T * T = T) (X : A) :
    (tripotentFrameOfTripotent hT).gradeP1 X + (tripotentFrameOfTripotent hT).gradeM1 X =
      sandwichProj1 T X := by
  rw [← sandwichProj1_eq_gradeP1_add_gradeM1, tripotentFrameOfTripotent_J hT]

/-- Integer-indexed grade projector associated to a `TripotentFrame A`. -/
def gradeProj (F : TripotentFrame A) (k : ℤ) (X : A) : A :=
  if k = 2 then F.gradeP2 X
  else if k = 1 then F.gradeP1 X
  else if k = 0 then F.grade0 X
  else if k = -1 then F.gradeM1 X
  else if k = -2 then F.gradeM2 X
  else 0

/-- Eigenspace submodule `g_k = { X | [F.J, X] = k • X }` for `k : ℤ`. -/
def gradeSubmodule (F : TripotentFrame A) (k : ℤ) : Submodule ℝ A where
  carrier := { X : A | F.J * X - X * F.J = (k : ℝ) • X }
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    calc F.J * (x + y) - (x + y) * F.J
        = (F.J * x - x * F.J) + (F.J * y - y * F.J) := by noncomm_ring
      _ = (k : ℝ) • x + (k : ℝ) • y := by rw [hx, hy]
      _ = (k : ℝ) • (x + y) := (smul_add _ _ _).symm
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    calc F.J * (c • x) - (c • x) * F.J
        = c • (F.J * x - x * F.J) := by
            simp only [mul_smul_comm, smul_mul_assoc, smul_sub]
      _ = c • ((k : ℝ) • x) := by rw [hx]
      _ = (k : ℝ) • (c • x) := smul_comm c (k : ℝ) x

private lemma gradeP2_adJ (F : TripotentFrame A) (X : A) :
    F.gradeP2 (F.J * X - X * F.J) = (2 : ℝ) • F.gradeP2 X := by
  unfold TripotentFrame.gradeP2
  calc F.Pp * (F.J * X - X * F.J) * F.Pm
      = (F.Pp * F.J) * X * F.Pm - F.Pp * X * (F.J * F.Pm) := by noncomm_ring
    _ = F.Pp * X * F.Pm - F.Pp * X * (-F.Pm) := by rw [F.Pp_J, F.J_Pm]
    _ = 2 • (F.Pp * X * F.Pm) := by rw [two_smul]; noncomm_ring
    _ = (2 : ℝ) • (F.Pp * X * F.Pm) := (Nat.cast_smul_eq_nsmul ℝ 2 _).symm

private lemma gradeP1_adJ (F : TripotentFrame A) (X : A) :
    F.gradeP1 (F.J * X - X * F.J) = (1 : ℝ) • F.gradeP1 X := by
  unfold TripotentFrame.gradeP1
  calc F.Pp * (F.J * X - X * F.J) * F.P0 + F.P0 * (F.J * X - X * F.J) * F.Pm
      = (F.Pp * F.J) * X * F.P0 - F.Pp * X * (F.J * F.P0) +
        ((F.P0 * F.J) * X * F.Pm - F.P0 * X * (F.J * F.Pm)) := by noncomm_ring
    _ = F.Pp * X * F.P0 - F.Pp * X * 0 + (0 * X * F.Pm - F.P0 * X * (-F.Pm)) := by
          rw [F.Pp_J, F.J_P0, F.P0_J, F.J_Pm]
    _ = (1 : ℝ) • (F.Pp * X * F.P0 + F.P0 * X * F.Pm) := by
          rw [one_smul]; noncomm_ring

private lemma grade0_adJ (F : TripotentFrame A) (X : A) :
    F.grade0 (F.J * X - X * F.J) = (0 : ℝ) • F.grade0 X := by
  unfold TripotentFrame.grade0
  calc F.Pp * (F.J * X - X * F.J) * F.Pp + F.P0 * (F.J * X - X * F.J) * F.P0 +
        F.Pm * (F.J * X - X * F.J) * F.Pm
      = (F.Pp * F.J) * X * F.Pp - F.Pp * X * (F.J * F.Pp) +
        ((F.P0 * F.J) * X * F.P0 - F.P0 * X * (F.J * F.P0)) +
        ((F.Pm * F.J) * X * F.Pm - F.Pm * X * (F.J * F.Pm)) := by noncomm_ring
    _ = (F.Pp * X * F.Pp - F.Pp * X * F.Pp) + (0 * X * F.P0 - F.P0 * X * 0) +
        ((-F.Pm) * X * F.Pm - F.Pm * X * (-F.Pm)) := by
          rw [F.Pp_J, F.J_Pp, F.P0_J, F.J_P0, F.Pm_J, F.J_Pm]
    _ = 0 := by noncomm_ring
    _ = (0 : ℝ) • _ := (zero_smul ℝ _).symm

private lemma gradeM1_adJ (F : TripotentFrame A) (X : A) :
    F.gradeM1 (F.J * X - X * F.J) = (-1 : ℝ) • F.gradeM1 X := by
  unfold TripotentFrame.gradeM1
  calc F.P0 * (F.J * X - X * F.J) * F.Pp + F.Pm * (F.J * X - X * F.J) * F.P0
      = (F.P0 * F.J) * X * F.Pp - F.P0 * X * (F.J * F.Pp) +
        ((F.Pm * F.J) * X * F.P0 - F.Pm * X * (F.J * F.P0)) := by noncomm_ring
    _ = (0 * X * F.Pp - F.P0 * X * F.Pp) + ((-F.Pm) * X * F.P0 - F.Pm * X * 0) := by
          rw [F.P0_J, F.J_Pp, F.Pm_J, F.J_P0]
    _ = (-1 : ℝ) • (F.P0 * X * F.Pp + F.Pm * X * F.P0) := by
          rw [neg_one_smul]; noncomm_ring

private lemma gradeM2_adJ (F : TripotentFrame A) (X : A) :
    F.gradeM2 (F.J * X - X * F.J) = (-2 : ℝ) • F.gradeM2 X := by
  unfold TripotentFrame.gradeM2
  calc F.Pm * (F.J * X - X * F.J) * F.Pp
      = (F.Pm * F.J) * X * F.Pp - F.Pm * X * (F.J * F.Pp) := by noncomm_ring
    _ = (-F.Pm) * X * F.Pp - F.Pm * X * F.Pp := by rw [F.Pm_J, F.J_Pp]
    _ = -(2 • (F.Pm * X * F.Pp)) := by rw [two_smul]; noncomm_ring
    _ = (-2 : ℝ) • (F.Pm * X * F.Pp) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, neg_smul, Nat.cast_smul_eq_nsmul]

private lemma gradeP2_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    F.gradeP2 (c • X) = c • F.gradeP2 X := by
  unfold TripotentFrame.gradeP2
  simp only [mul_smul_comm, smul_mul_assoc]

private lemma gradeP1_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    F.gradeP1 (c • X) = c • F.gradeP1 X := by
  unfold TripotentFrame.gradeP1
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma grade0_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    F.grade0 (c • X) = c • F.grade0 X := by
  unfold TripotentFrame.grade0
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma gradeM1_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    F.gradeM1 (c • X) = c • F.gradeM1 X := by
  unfold TripotentFrame.gradeM1
  simp only [mul_smul_comm, smul_mul_assoc, smul_add]

private lemma gradeM2_smul (F : TripotentFrame A) (c : ℝ) (X : A) :
    F.gradeM2 (c • X) = c • F.gradeM2 X := by
  unfold TripotentFrame.gradeM2
  simp only [mul_smul_comm, smul_mul_assoc]

private lemma eq_zero_of_smul_eq_smul {c d : ℝ} {x : A} (hcd : c ≠ d) (h : c • x = d • x) :
    x = 0 := by
  have hdiff : (c - d) • x = 0 := by
    rw [sub_smul, h, sub_self]
  have hne : c - d ≠ 0 := sub_ne_zero.mpr hcd
  calc x = ((c - d)⁻¹ * (c - d)) • x := by rw [inv_mul_cancel₀ hne, one_smul]
    _ = (c - d)⁻¹ • ((c - d) • x) := mul_smul _ _ _
    _ = 0 := by rw [hdiff, smul_zero]

/-- Every grade component `gradeProj F k X` lies in `gradeSubmodule F k`. -/
theorem gradeProj_mem_gradeSubmodule (F : TripotentFrame A) (k : ℤ) (X : A) :
    gradeProj F k X ∈ gradeSubmodule F k := by
  have heig := F.adJ_eigenvalues X
  change F.J * gradeProj F k X - gradeProj F k X * F.J = (k : ℝ) • gradeProj F k X
  unfold gradeProj
  split_ifs with h2 h1 h0 hm1 hm2
  · subst h2
    simpa [show ((2 : ℤ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Nat.cast_smul_eq_nsmul,
      two_smul, two_mul] using heig.1
  · subst h1
    simpa using heig.2.1
  · subst h0
    simpa using heig.2.2.1
  · subst hm1
    simpa [neg_one_smul] using heig.2.2.2.1
  · subst hm2
    simpa [show ((-2 : ℤ) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, neg_smul, Nat.cast_smul_eq_nsmul,
      two_smul, two_mul] using heig.2.2.2.2
  · simp

/-- Eigenspace characterization: `X ∈ gradeSubmodule F k` if and only if `gradeProj F k X = X`. -/
theorem mem_gradeSubmodule_iff_gradeProj (F : TripotentFrame A) (k : ℤ) (X : A) :
    X ∈ gradeSubmodule F k ↔ gradeProj F k X = X := by
  constructor
  · intro hX
    change F.J * X - X * F.J = (k : ℝ) • X at hX
    have hp2 : k ≠ 2 → F.gradeP2 X = 0 := fun hk => by
      have h := congrArg F.gradeP2 hX
      rw [gradeP2_adJ, gradeP2_smul] at h
      exact eq_zero_of_smul_eq_smul (fun heq => hk (by
        have : (2 : ℝ) = (k : ℝ) := heq
        exact_mod_cast this.symm)) h
    have hp1 : k ≠ 1 → F.gradeP1 X = 0 := fun hk => by
      have h := congrArg F.gradeP1 hX
      rw [gradeP1_adJ, gradeP1_smul] at h
      exact eq_zero_of_smul_eq_smul (fun heq => hk (by
        have : (1 : ℝ) = (k : ℝ) := heq
        exact_mod_cast this.symm)) h
    have hp0 : k ≠ 0 → F.grade0 X = 0 := fun hk => by
      have h := congrArg F.grade0 hX
      rw [grade0_adJ, grade0_smul] at h
      exact eq_zero_of_smul_eq_smul (fun heq => hk (by
        have : (0 : ℝ) = (k : ℝ) := heq
        exact_mod_cast this.symm)) h
    have hm1 : k ≠ -1 → F.gradeM1 X = 0 := fun hk => by
      have h := congrArg F.gradeM1 hX
      rw [gradeM1_adJ, gradeM1_smul] at h
      exact eq_zero_of_smul_eq_smul (fun heq => hk (by
        have : (-1 : ℝ) = (k : ℝ) := heq
        exact_mod_cast this.symm)) h
    have hm2 : k ≠ -2 → F.gradeM2 X = 0 := fun hk => by
      have h := congrArg F.gradeM2 hX
      rw [gradeM2_adJ, gradeM2_smul] at h
      exact eq_zero_of_smul_eq_smul (fun heq => hk (by
        have : (-2 : ℝ) = (k : ℝ) := heq
        exact_mod_cast this.symm)) h
    have hres := F.five_grade_resolution X
    unfold gradeProj
    split_ifs with h2 h1 h0 hneg1 hneg2
    · have z1 := hp1 (by omega)
      have z0 := hp0 (by omega)
      have zm1 := hm1 (by omega)
      have zm2 := hm2 (by omega)
      rw [z1, z0, zm1, zm2] at hres
      simpa using hres.symm
    · have z2 := hp2 h2
      have z0 := hp0 (by omega)
      have zm1 := hm1 (by omega)
      have zm2 := hm2 (by omega)
      rw [z2, z0, zm1, zm2] at hres
      simpa using hres.symm
    · have z2 := hp2 h2
      have z1 := hp1 h1
      have zm1 := hm1 (by omega)
      have zm2 := hm2 (by omega)
      rw [z2, z1, zm1, zm2] at hres
      simpa using hres.symm
    · have z2 := hp2 h2
      have z1 := hp1 h1
      have z0 := hp0 h0
      have zm2 := hm2 (by omega)
      rw [z2, z1, z0, zm2] at hres
      simpa using hres.symm
    · have z2 := hp2 h2
      have z1 := hp1 h1
      have z0 := hp0 h0
      have zm1 := hm1 hneg1
      rw [z2, z1, z0, zm1] at hres
      simpa using hres.symm
    · have z2 := hp2 h2
      have z1 := hp1 h1
      have z0 := hp0 h0
      have zm1 := hm1 hneg1
      have zm2 := hm2 hneg2
      rw [z2, z1, z0, zm1, zm2] at hres
      simpa using hres.symm
  · intro hproj
    rw [← hproj]
    exact gradeProj_mem_gradeSubmodule F k X

/-- Outside `{-2, -1, 0, 1, 2}`, every grade submodule collapses to `⊥`. -/
theorem gradeSubmodule_eq_bot_of_outside (F : TripotentFrame A) {k : ℤ}
    (hk : k < -2 ∨ 2 < k) : gradeSubmodule F k = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [mem_gradeSubmodule_iff_gradeProj] at hX
  have hzero : gradeProj F k X = 0 := by
    unfold gradeProj
    rcases hk with hk | hk
    · split_ifs <;> first | rfl | omega
    · split_ifs <;> first | rfl | omega
  rw [← hX, hzero, Submodule.mem_bot]

/-- Any tripotent `T^3 = T` induces an `InfoGeometry.Algebra.FiveGradedIwasawa.IsFiveGraded`
    Lie algebra grading on `A`. -/
theorem isFiveGraded_of_tripotent {T : A} (hT : T * T * T = T) :
    IsFiveGraded T := by
  refine ⟨fun j X hX hj => ?_⟩
  let F := tripotentFrameOfTripotent hT
  have hJX : F.J * X - X * F.J = j • X := by
    simpa [F, tripotentFrameOfTripotent_J, InGrade, Ring.lie_def] using hX
  have hp2 : F.gradeP2 X = 0 := by
    have h := congrArg F.gradeP2 hJX
    rw [gradeP2_adJ, gradeP2_smul] at h
    exact eq_zero_of_smul_eq_smul (fun heq => hj.2.2.2.2 heq.symm) h
  have hp1 : F.gradeP1 X = 0 := by
    have h := congrArg F.gradeP1 hJX
    rw [gradeP1_adJ, gradeP1_smul] at h
    exact eq_zero_of_smul_eq_smul (fun heq => hj.2.2.2.1 heq.symm) h
  have hp0 : F.grade0 X = 0 := by
    have h := congrArg F.grade0 hJX
    rw [grade0_adJ, grade0_smul] at h
    exact eq_zero_of_smul_eq_smul (fun heq => hj.2.2.1 heq.symm) h
  have hm1 : F.gradeM1 X = 0 := by
    have h := congrArg F.gradeM1 hJX
    rw [gradeM1_adJ, gradeM1_smul] at h
    exact eq_zero_of_smul_eq_smul (fun heq => hj.2.1 heq.symm) h
  have hm2 : F.gradeM2 X = 0 := by
    have h := congrArg F.gradeM2 hJX
    rw [gradeM2_adJ, gradeM2_smul] at h
    exact eq_zero_of_smul_eq_smul (fun heq => hj.1 heq.symm) h
  have hres := F.five_grade_resolution X
  rw [hp2, hp1, hp0, hm1, hm2] at hres
  simpa using hres

/-- Lie bracket closure across all 25 grade pairs: `[g_i, g_j] ⊆ g_{i + j}`. -/
theorem tripotent_five_grade_lie_closure (F : TripotentFrame A) (i j : ℤ)
    {x y : A} (hx : x ∈ gradeSubmodule F i) (hy : y ∈ gradeSubmodule F j) :
    ⁅x, y⁆ ∈ gradeSubmodule F (i + j) := by
  change F.J * ⁅x, y⁆ - ⁅x, y⁆ * F.J = ((i + j : ℤ) : ℝ) • ⁅x, y⁆
  have hx' : ⁅F.J, x⁆ = (i : ℝ) • x := hx
  have hy' : ⁅F.J, y⁆ = (j : ℝ) • y := hy
  calc F.J * ⁅x, y⁆ - ⁅x, y⁆ * F.J
      = ⁅F.J, ⁅x, y⁆⁆ := rfl
    _ = ⁅⁅F.J, x⁆, y⁆ + ⁅x, ⁅F.J, y⁆⁆ := leibniz_lie F.J x y
    _ = ⁅(i : ℝ) • x, y⁆ + ⁅x, (j : ℝ) • y⁆ := by rw [hx', hy']
    _ = (i : ℝ) • ⁅x, y⁆ + (j : ℝ) • ⁅x, y⁆ := by rw [smul_lie, lie_smul]
    _ = ((i + j : ℤ) : ℝ) • ⁅x, y⁆ := by push_cast; rw [add_smul]

/-- Brackets whose sum of grades falls outside `[-2, 2]` vanish identically. -/
theorem tripotent_five_grade_lie_vanish_outside (F : TripotentFrame A) {i j : ℤ}
    (hij : i + j < -2 ∨ 2 < i + j) {x y : A}
    (hx : x ∈ gradeSubmodule F i) (hy : y ∈ gradeSubmodule F j) :
    ⁅x, y⁆ = 0 := by
  have hmem := tripotent_five_grade_lie_closure F i j hx hy
  rw [gradeSubmodule_eq_bot_of_outside F hij, Submodule.mem_bot] at hmem
  exact hmem

omit [Algebra ℝ A] in
/-- Complete 5-grade decomposition of any element `X : A` into `gradeProj F (-2..2) X`. -/
theorem tripotent_five_grade_sum_eq_top (F : TripotentFrame A) (X : A) :
    X = gradeProj F (-2) X + gradeProj F (-1) X + gradeProj F 0 X +
      gradeProj F 1 X + gradeProj F 2 X := by
  have hres := F.five_grade_resolution X
  have hp2 : gradeProj F 2 X = F.gradeP2 X := rfl
  have hp1 : gradeProj F 1 X = F.gradeP1 X := by simp [gradeProj]
  have hp0 : gradeProj F 0 X = F.grade0 X := by simp [gradeProj]
  have hm1 : gradeProj F (-1) X = F.gradeM1 X := by simp [gradeProj]
  have hm2 : gradeProj F (-2) X = F.gradeM2 X := by simp [gradeProj]
  rw [hp2, hp1, hp0, hm1, hm2]
  calc X = F.gradeP2 X + F.gradeP1 X + F.grade0 X + F.gradeM1 X + F.gradeM2 X := hres
    _ = F.gradeM2 X + F.gradeM1 X + F.grade0 X + F.gradeP1 X + F.gradeP2 X := by abel

section InvolutionCollapse

omit [Algebra ℝ A] in
/-- Every involution `W^2 = 1` is a tripotent `W^3 = W`. -/
theorem involution_is_tripotent {W : A} (hW : W * W = 1) : W * W * W = W := by
  rw [hW, one_mul]

/-- For an involution `W^2 = 1`, the zero Peirce projector vanishes identically (`P_0 = 0`)
    and `P_+ + P_- = 1`. -/
theorem involution_peirceZero_eq_zero {W : A} (hW : W * W = 1) :
    peirceZero W = 0 ∧ peircePlus W + peirceMinus W = 1 := by
  refine ⟨?_, ?_⟩
  · unfold peirceZero
    rw [hW, sub_self]
  · have hsum := (peirce_relations_of_tripotent (involution_is_tripotent hW)).2.2.2.2.2.2.2.2.2.2.2
    rw [hsum, hW]

/-- Left multiplication by the Peirce projectors `P_+` and `P_-` of an involution `W^2 = 1`
    coincides with `LinearInvolutionProjectors.plus` and `LinearInvolutionProjectors.minus`. -/
theorem involution_peirce_eq_linearInvolutionProjectors (W : A) (hW : W * W = 1) :
    plus (LinearMap.mulLeft ℝ W) (1 / 2 : ℝ) = LinearMap.mulLeft ℝ (peircePlus W) ∧
    minus (LinearMap.mulLeft ℝ W) (1 / 2 : ℝ) = LinearMap.mulLeft ℝ (peirceMinus W) := by
  refine ⟨?_, ?_⟩
  · ext X
    change (1 / 2 : ℝ) • (X + W * X) = peircePlus W * X
    unfold peircePlus
    rw [hW, smul_mul_assoc, one_add_mul]
  · ext X
    change (1 / 2 : ℝ) • (X - W * X) = peirceMinus W * X
    unfold peirceMinus
    rw [hW, smul_mul_assoc, sub_mul, one_mul]

/-- For an involution `W^2 = 1`, the odd grades `g_{+1}` and `g_{-1}` collapse to zero. -/
theorem involution_odd_grades_zero {W : A} (hW : W * W = 1) (X : A) :
    (tripotentFrameOfTripotent (involution_is_tripotent hW)).gradeP1 X = 0 ∧
    (tripotentFrameOfTripotent (involution_is_tripotent hW)).gradeM1 X = 0 := by
  have hP0 : (tripotentFrameOfTripotent (involution_is_tripotent hW)).P0 = 0 := by
    rw [tripotentFrameOfTripotent_P0]
    exact (involution_peirceZero_eq_zero hW).1
  refine ⟨?_, ?_⟩
  · unfold TripotentFrame.gradeP1
    rw [hP0]
    simp
  · unfold TripotentFrame.gradeM1
    rw [hP0]
    simp

/-- For an involution `W^2 = 1`, the odd eigenspace submodules `g_1` and `g_{-1}` are `⊥`. -/
theorem involution_gradeSubmodule_odd_bot {W : A} (hW : W * W = 1) :
    gradeSubmodule (tripotentFrameOfTripotent (involution_is_tripotent hW)) 1 = ⊥ ∧
    gradeSubmodule (tripotentFrameOfTripotent (involution_is_tripotent hW)) (-1) = ⊥ := by
  let F := tripotentFrameOfTripotent (involution_is_tripotent hW)
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro X hX
    rw [mem_gradeSubmodule_iff_gradeProj] at hX
    have hp1 : gradeProj F 1 X = F.gradeP1 X := by simp [gradeProj]
    rw [hp1, (involution_odd_grades_zero hW X).1] at hX
    rw [← hX, Submodule.mem_bot]
  · rw [eq_bot_iff]
    intro X hX
    rw [mem_gradeSubmodule_iff_gradeProj] at hX
    have hm1 : gradeProj F (-1) X = F.gradeM1 X := by simp [gradeProj]
    rw [hm1, (involution_odd_grades_zero hW X).2] at hX
    rw [← hX, Submodule.mem_bot]

/-- Involution collapse to the even 3-grading `g_{-2} ⊕ g_0 ⊕ g_{+2}`. -/
theorem involution_three_grade_resolution {W : A} (hW : W * W = 1) (X : A) :
    let F := tripotentFrameOfTripotent (involution_is_tripotent hW)
    X = F.gradeM2 X + F.grade0 X + F.gradeP2 X := by
  intro F
  have hres := F.five_grade_resolution X
  have hodd := involution_odd_grades_zero hW X
  rw [hodd.1, hodd.2] at hres
  calc X = F.gradeP2 X + 0 + F.grade0 X + 0 + F.gradeM2 X := hres
    _ = F.gradeM2 X + F.grade0 X + F.gradeP2 X := by abel

omit [Algebra ℝ A] in
/-- For an involution `W^2 = 1`, `ad_W` satisfies the cubic minimal polynomial `ad_W^3 = 4 ad_W`. -/
theorem involution_ad_cubic_poly {W : A} (hW : W * W = 1) (X : A) :
    ad W (ad W (ad W X)) = 4 * ad W X := by
  have h1 := ad_cube_eq W X (involution_is_tripotent hW)
  have hmid : W * ad W X * W = -ad W X := by
    calc W * ad W X * W = (W * W) * X * W - W * X * (W * W) := by
            dsimp [ad]; noncomm_ring
      _ = X * W - W * X := by rw [hW]; noncomm_ring
      _ = -ad W X := by dsimp [ad]; noncomm_ring
  rw [h1, hmid]
  noncomm_ring

/-- Explicit 3-grade Lie bracket closure for an involution `W^2 = 1`:
    `[g_{±2}, g_{±2}] = 0`, `[g_2, g_{-2}] ⊆ g_0`, `[g_0, g_{±2}] ⊆ g_{±2}`, `[g_0, g_0] ⊆ g_0`. -/
theorem involution_three_grade_brackets {W : A} (hW : W * W = 1) :
    let F := tripotentFrameOfTripotent (involution_is_tripotent hW)
    (∀ {x y : A}, x ∈ gradeSubmodule F 2 → y ∈ gradeSubmodule F 2 → ⁅x, y⁆ = 0) ∧
    (∀ {x y : A}, x ∈ gradeSubmodule F (-2) → y ∈ gradeSubmodule F (-2) → ⁅x, y⁆ = 0) ∧
    (∀ {x y : A}, x ∈ gradeSubmodule F 2 → y ∈ gradeSubmodule F (-2) → ⁅x, y⁆ ∈ gradeSubmodule F 0) ∧
    (∀ {x y : A}, x ∈ gradeSubmodule F 0 → y ∈ gradeSubmodule F 2 → ⁅x, y⁆ ∈ gradeSubmodule F 2) ∧
    (∀ {x y : A}, x ∈ gradeSubmodule F 0 → y ∈ gradeSubmodule F (-2) → ⁅x, y⁆ ∈ gradeSubmodule F (-2)) ∧
    (∀ {x y : A}, x ∈ gradeSubmodule F 0 → y ∈ gradeSubmodule F 0 → ⁅x, y⁆ ∈ gradeSubmodule F 0) := by
  intro F
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    exact tripotent_five_grade_lie_vanish_outside F (by omega) hx hy
  · intro x y hx hy
    exact tripotent_five_grade_lie_vanish_outside F (by omega) hx hy
  · intro x y hx hy
    simpa using tripotent_five_grade_lie_closure F 2 (-2) hx hy
  · intro x y hx hy
    simpa using tripotent_five_grade_lie_closure F 0 2 hx hy
  · intro x y hx hy
    simpa using tripotent_five_grade_lie_closure F 0 (-2) hx hy
  · intro x y hx hy
    simpa using tripotent_five_grade_lie_closure F 0 0 hx hy

end InvolutionCollapse

end PeirceAndFiveGrading

#print axioms ad_comm_adDrazin4
#print axioms ad_cube_eq
#print axioms ad_five_grading_poly
#print axioms ad_adDrazin4_ad
#print axioms adDrazin4_ad_adDrazin4
#print axioms ad_adDrazin4_eq_tanProj4
#print axioms tangent_of_ad
#print axioms tanProj4_eq_of_tangent
#print axioms sandwichProj1_idemp
#print axioms sandwichProj2_idemp
#print axioms sandwichProj2_sandwichProj1
#print axioms sandwichProj1_sandwichProj2
#print axioms sandwichProj2_add_sandwichProj1_eq_tanProj4
#print axioms sandwichProj2_add_sandwichProj1_eq_inv4_tanProj4
#print axioms mem_range_ad_iff_tanProj4_eq
#print axioms mem_range_ad_iff_tangent_eq
#print axioms tanProj4_eq_iff_tangent_eq
#print axioms mem_range_ad_iff_sandwichProj_sum_eq
#print axioms sandwichProj1_eq_gradeP1_add_gradeM1
#print axioms two_mul_gradeP2_add_gradeM2
#print axioms sandwichProj2_eq_gradeP2_add_gradeM2
#print axioms peirce_relations_of_tripotent
#print axioms tripotentFrameOfTripotent_J
#print axioms tripotentFrameOfTripotent_P0
#print axioms gradeP2_add_gradeM2_eq_half_sandwich
#print axioms sandwichProj2_eq_smul_half
#print axioms tripotentFrameOfTripotent_gradeP2_add_gradeM2
#print axioms tripotentFrameOfTripotent_gradeP1_add_gradeM1
#print axioms gradeProj_mem_gradeSubmodule
#print axioms mem_gradeSubmodule_iff_gradeProj
#print axioms gradeSubmodule_eq_bot_of_outside
#print axioms isFiveGraded_of_tripotent
#print axioms tripotent_five_grade_lie_closure
#print axioms tripotent_five_grade_lie_vanish_outside
#print axioms tripotent_five_grade_sum_eq_top
#print axioms involution_is_tripotent
#print axioms involution_peirceZero_eq_zero
#print axioms involution_peirce_eq_linearInvolutionProjectors
#print axioms involution_odd_grades_zero
#print axioms involution_gradeSubmodule_odd_bot
#print axioms involution_three_grade_resolution
#print axioms involution_ad_cubic_poly
#print axioms involution_three_grade_brackets

end InfoGeometry.Tripotent5FrameDynamics
