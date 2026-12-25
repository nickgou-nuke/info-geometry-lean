/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.Drazin

/-!
# Fourth Roots of Identity, Tripotent / Anti-Tripotent Splitting, and Drazin Periodic-4

Unifies complex (`J^2 = -1`), para-complex (`K^2 = +1`), tripotent (`A^3 = +A`),
anti-tripotent (`B^3 = -B`), and index-`k` Drazin radical (`N^k = 0`) structures
under the single polynomial hierarchy:
1. `T^4 = 1`: `T^2` is an involution, with complementary Peirce idempotents;
   the corresponding parts square to `+P` and `-Q` respectively.
2. `T^5 = T`: `T(T^2 - 1)(T^2 + 1) = 0` splits `T = T_tri + T_anti` into orthogonal
   tripotent (`T_tri^3 = +T_tri`) and anti-tripotent (`T_anti^3 = -T_anti`) parts
   with index-1 Drazin inverse `T^D = T^3 = T_tri - T_anti`.
3. `T^{k+4} = T^k`: `T = T_core + N_rad` splits into a `5`-potent core `T_core^5 = T_core`
   and a nilpotent Drazin radical `N_rad ^ max k 1 = 0`, with unique Drazin inverse
   `T^D = T^{4(k+1)+3} = T_tri - T_anti`.
-/

set_option autoImplicit false

namespace InfoGeometry.Algebraic.TripotentAntitripotentDrazin

section Helpers

variable {A : Type*} [Ring A] [Invertible (2 : A)]

omit [Invertible (2 : A)] in
theorem two_commute (x : A) : (2 : A) * x = x * 2 := by
  rw [two_mul, mul_two]

theorem invOfTwo_commute (x : A) : (⅟(2 : A)) * x = x * ⅟(2 : A) := by
  calc (⅟(2 : A)) * x
      = (⅟(2 : A)) * x * ((2 : A) * ⅟(2 : A)) := by rw [mul_invOf_self, mul_one]
    _ = (⅟(2 : A)) * (x * (2 : A)) * ⅟(2 : A) := by simp only [mul_assoc]
    _ = (⅟(2 : A)) * ((2 : A) * x) * ⅟(2 : A) := by rw [two_commute x]
    _ = ((⅟(2 : A)) * (2 : A)) * x * ⅟(2 : A) := by simp only [mul_assoc]
    _ = x * ⅟(2 : A) := by rw [invOf_mul_self, one_mul]

theorem two_mul_invOfTwo : (2 : A) * ⅟(2 : A) = 1 :=
  mul_invOf_self (2 : A)

theorem invOfTwo_mul_two : ⅟(2 : A) * (2 : A) = 1 :=
  invOf_mul_self (2 : A)

theorem invOfTwo_add_invOfTwo : (⅟(2 : A)) + ⅟(2 : A) = 1 := by
  rw [← two_mul, two_mul_invOfTwo]

end Helpers

section FourthRoot

variable {A : Type*} [Ring A] [Invertible (2 : A)]

def peircePos4 (T : A) : A := ⅟(2 : A) * (1 + T ^ 2)
def peirceNeg4 (T : A) : A := ⅟(2 : A) * (1 - T ^ 2)

/-- The para-complex (split-complex) part supported on the positive Peirce idempotent. -/
def paraComplexPart4 (T : A) : A := T * peircePos4 T

/-- The complex part supported on the negative Peirce idempotent. -/
def complexPart4 (T : A) : A := T * peirceNeg4 T

theorem peircePos4_add_peirceNeg4 (T : A) :
    peircePos4 T + peirceNeg4 T = 1 := by
  unfold peircePos4 peirceNeg4
  calc
    ⅟(2 : A) * (1 + T ^ 2) + ⅟(2 : A) * (1 - T ^ 2)
        = ⅟(2 : A) * ((1 + T ^ 2) + (1 - T ^ 2)) := by rw [← mul_add]
    _ = ⅟(2 : A) * (2 : A) := by congr 1; noncomm_ring; simp
    _ = 1 := invOfTwo_mul_two

theorem peircePos4_idem {T : A} (hT : T ^ 4 = 1) :
    peircePos4 T * peircePos4 T = peircePos4 T := by
  unfold peircePos4
  have hT4 : T ^ 2 * T ^ 2 = 1 := by
    calc T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
      _ = 1 := hT
  calc (⅟(2 : A) * (1 + T ^ 2)) * (⅟(2 : A) * (1 + T ^ 2))
      = ⅟(2 : A) * ((1 + T ^ 2) * ⅟(2 : A)) * (1 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 + T ^ 2)) * (1 + T ^ 2) := by rw [← invOfTwo_commute]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((1 + T ^ 2) * (1 + T ^ 2)) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * (1 + T ^ 2 + T ^ 2 + T ^ 2 * T ^ 2) := by noncomm_ring
    _ = ⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (1 + T ^ 2)) := by rw [hT4]; noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * 2) * (1 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (1 + T ^ 2) := by rw [invOfTwo_mul_two, mul_one]

theorem peirceNeg4_idem {T : A} (hT : T ^ 4 = 1) :
    peirceNeg4 T * peirceNeg4 T = peirceNeg4 T := by
  unfold peirceNeg4
  have hT4 : T ^ 2 * T ^ 2 = 1 := by
    calc T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
      _ = 1 := hT
  calc (⅟(2 : A) * (1 - T ^ 2)) * (⅟(2 : A) * (1 - T ^ 2))
      = ⅟(2 : A) * ((1 - T ^ 2) * ⅟(2 : A)) * (1 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 - T ^ 2)) * (1 - T ^ 2) := by rw [← invOfTwo_commute]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((1 - T ^ 2) * (1 - T ^ 2)) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * (1 - T ^ 2 - T ^ 2 + T ^ 2 * T ^ 2) := by noncomm_ring
    _ = ⅟(2 : A) * ⅟(2 : A) * ((2 : A) * (1 - T ^ 2)) := by rw [hT4]; noncomm_ring
    _ = ⅟(2 : A) * (⅟(2 : A) * 2) * (1 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (1 - T ^ 2) := by rw [invOfTwo_mul_two, mul_one]

theorem peircePos4_mul_peirceNeg4 {T : A} (hT : T ^ 4 = 1) :
    peircePos4 T * peirceNeg4 T = 0 := by
  unfold peircePos4 peirceNeg4
  have hT4 : T ^ 2 * T ^ 2 = 1 := by
    calc T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
      _ = 1 := hT
  calc (⅟(2 : A) * (1 + T ^ 2)) * (⅟(2 : A) * (1 - T ^ 2))
      = ⅟(2 : A) * ((1 + T ^ 2) * ⅟(2 : A)) * (1 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 + T ^ 2)) * (1 - T ^ 2) := by rw [← invOfTwo_commute]
    _ = ⅟(2 : A) * ⅟(2 : A) * (1 - T ^ 2 * T ^ 2) := by
          simp only [mul_assoc]
          congr 1
          noncomm_ring
    _ = 0 := by rw [hT4, sub_self, mul_zero]

theorem peirceNeg4_mul_peircePos4 {T : A} (hT : T ^ 4 = 1) :
    peirceNeg4 T * peircePos4 T = 0 := by
  unfold peircePos4 peirceNeg4
  have hT4 : T ^ 2 * T ^ 2 = 1 := by
    calc T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
      _ = 1 := hT
  calc (⅟(2 : A) * (1 - T ^ 2)) * (⅟(2 : A) * (1 + T ^ 2))
      = ⅟(2 : A) * ((1 - T ^ 2) * ⅟(2 : A)) * (1 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * (1 - T ^ 2)) * (1 + T ^ 2) := by rw [← invOfTwo_commute]
    _ = ⅟(2 : A) * ⅟(2 : A) * (1 - T ^ 2 * T ^ 2) := by
          simp only [mul_assoc]
          congr 1
          noncomm_ring
    _ = 0 := by rw [hT4, sub_self, mul_zero]

theorem commute_peircePos4 (T : A) : T * peircePos4 T = peircePos4 T * T := by
  unfold peircePos4
  calc T * (⅟(2 : A) * (1 + T ^ 2))
      = (T * ⅟(2 : A)) * (1 + T ^ 2) := by simp only [mul_assoc]
    _ = (⅟(2 : A) * T) * (1 + T ^ 2) := by rw [invOfTwo_commute]
    _ = ⅟(2 : A) * (T * (1 + T ^ 2)) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ((1 + T ^ 2) * T) := by congr 1; noncomm_ring
    _ = (⅟(2 : A) * (1 + T ^ 2)) * T := by simp only [mul_assoc]

theorem commute_peirceNeg4 (T : A) : T * peirceNeg4 T = peirceNeg4 T * T := by
  unfold peirceNeg4
  calc T * (⅟(2 : A) * (1 - T ^ 2))
      = (T * ⅟(2 : A)) * (1 - T ^ 2) := by simp only [mul_assoc]
    _ = (⅟(2 : A) * T) * (1 - T ^ 2) := by rw [invOfTwo_commute]
    _ = ⅟(2 : A) * (T * (1 - T ^ 2)) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ((1 - T ^ 2) * T) := by congr 1; noncomm_ring
    _ = (⅟(2 : A) * (1 - T ^ 2)) * T := by simp only [mul_assoc]

theorem paraComplexPart4_add_complexPart4 (T : A) :
    paraComplexPart4 T + complexPart4 T = T := by
  unfold paraComplexPart4 complexPart4
  rw [← mul_add, peircePos4_add_peirceNeg4, mul_one]

theorem paraComplexPart4_sq {T : A} (hT : T ^ 4 = 1) :
    paraComplexPart4 T ^ 2 = peircePos4 T := by
  unfold paraComplexPart4
  have hcomm : peircePos4 T * T = T * peircePos4 T := (commute_peircePos4 T).symm
  have hT2 : T ^ 2 * peircePos4 T = peircePos4 T := by
    unfold peircePos4
    calc T ^ 2 * (⅟(2 : A) * (1 + T ^ 2))
        = (T ^ 2 * ⅟(2 : A)) * (1 + T ^ 2) := by simp only [mul_assoc]
      _ = (⅟(2 : A) * T ^ 2) * (1 + T ^ 2) := by rw [invOfTwo_commute]
      _ = ⅟(2 : A) * (T ^ 2 + T ^ 4) := by simp only [mul_assoc]; congr 1; noncomm_ring
      _ = ⅟(2 : A) * (1 + T ^ 2) := by rw [hT, add_comm]
  calc (T * peircePos4 T) ^ 2
      = T * (peircePos4 T * T) * peircePos4 T := by noncomm_ring
    _ = T * (T * peircePos4 T) * peircePos4 T := by rw [hcomm]
    _ = T ^ 2 * (peircePos4 T * peircePos4 T) := by
          rw [sq]; simp only [mul_assoc]
    _ = T ^ 2 * peircePos4 T := by rw [peircePos4_idem hT]
    _ = peircePos4 T := hT2

theorem complexPart4_sq {T : A} (hT : T ^ 4 = 1) :
    complexPart4 T ^ 2 = -peirceNeg4 T := by
  unfold complexPart4
  have hcomm : peirceNeg4 T * T = T * peirceNeg4 T := (commute_peirceNeg4 T).symm
  have hT2 : T ^ 2 * peirceNeg4 T = -peirceNeg4 T := by
    unfold peirceNeg4
    calc T ^ 2 * (⅟(2 : A) * (1 - T ^ 2))
        = (T ^ 2 * ⅟(2 : A)) * (1 - T ^ 2) := by simp only [mul_assoc]
      _ = (⅟(2 : A) * T ^ 2) * (1 - T ^ 2) := by rw [invOfTwo_commute]
      _ = ⅟(2 : A) * (T ^ 2 - T ^ 4) := by simp only [mul_assoc]; congr 1; noncomm_ring
      _ = ⅟(2 : A) * (-(1 - T ^ 2)) := by rw [hT]; congr 1; noncomm_ring
      _ = -(⅟(2 : A) * (1 - T ^ 2)) := by rw [mul_neg]
  calc (T * peirceNeg4 T) ^ 2
      = T * (peirceNeg4 T * T) * peirceNeg4 T := by noncomm_ring
    _ = T * (T * peirceNeg4 T) * peirceNeg4 T := by rw [hcomm]
    _ = T ^ 2 * (peirceNeg4 T * peirceNeg4 T) := by
          rw [sq]; simp only [mul_assoc]
    _ = T ^ 2 * peirceNeg4 T := by rw [peirceNeg4_idem hT]
    _ = -peirceNeg4 T := hT2

theorem paraComplexPart4_mul_complexPart4 {T : A} (hT : T ^ 4 = 1) :
    paraComplexPart4 T * complexPart4 T = 0 := by
  unfold paraComplexPart4 complexPart4
  calc (T * peircePos4 T) * (T * peirceNeg4 T)
      = T * (peircePos4 T * T) * peirceNeg4 T := by simp only [mul_assoc]
    _ = T * (T * peircePos4 T) * peirceNeg4 T := by rw [← commute_peircePos4]
    _ = T * T * (peircePos4 T * peirceNeg4 T) := by simp only [mul_assoc]
    _ = 0 := by rw [peircePos4_mul_peirceNeg4 hT, mul_zero]

theorem complexPart4_mul_paraComplexPart4 {T : A} (hT : T ^ 4 = 1) :
    complexPart4 T * paraComplexPart4 T = 0 := by
  unfold complexPart4 paraComplexPart4
  calc (T * peirceNeg4 T) * (T * peircePos4 T)
      = T * (peirceNeg4 T * T) * peircePos4 T := by simp only [mul_assoc]
    _ = T * (T * peirceNeg4 T) * peircePos4 T := by rw [← commute_peirceNeg4]
    _ = T * T * (peirceNeg4 T * peircePos4 T) := by simp only [mul_assoc]
    _ = 0 := by rw [peirceNeg4_mul_peircePos4 hT, mul_zero]

end FourthRoot

section FourthRootDrazin

variable {A : Type*} [Ring A]

/-- A fourth root of identity is invertible, with index-zero Drazin inverse `T^3`.
    Its Drazin core projector is therefore the identity and its radical is zero. -/
theorem fourthRoot_drazinInverse {T : A} (hT : T ^ 4 = 1) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse T (T ^ 3) 0 := by
  apply InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk
  · noncomm_ring
  · have h7 : T ^ 7 = T ^ 3 := by
      calc
        T ^ 7 = T ^ 4 * T ^ 3 := by noncomm_ring
        _ = T ^ 3 := by rw [hT, one_mul]
    calc
      T ^ 3 * T * T ^ 3 = T ^ 7 := by noncomm_ring
      _ = T ^ 3 := h7
  · rw [zero_add, pow_one, pow_zero]
    calc
      T * T ^ 3 = T ^ 4 := by noncomm_ring
      _ = 1 := hT

theorem fourthRoot_drazinProjection_eq_one {T : A} (hT : T ^ 4 = 1) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T (T ^ 3) = 1 := by
  change T * T ^ 3 = 1
  calc
    T * T ^ 3 = T ^ 4 := by noncomm_ring
    _ = 1 := hT

end FourthRootDrazin

section FifthRootUnity

variable {A : Type*} [Ring A]

/-- A literal fifth root of unity (`T^5 = 1`) has inverse `T^4`.
    This is distinct from the `5`-potent relation `T^5 = T` below, which yields
    the tripotent / anti-tripotent splitting. -/
theorem fifthRootUnity_drazinInverse {T : A} (hT : T ^ 5 = 1) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse T (T ^ 4) 0 := by
  apply InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk
  · noncomm_ring
  · have h9 : T ^ 9 = T ^ 4 := by
      calc
        T ^ 9 = T ^ 5 * T ^ 4 := by noncomm_ring
        _ = T ^ 4 := by rw [hT, one_mul]
    calc
      T ^ 4 * T * T ^ 4 = T ^ 9 := by noncomm_ring
      _ = T ^ 4 := h9
  · rw [zero_add, pow_one, pow_zero]
    calc
      T * T ^ 4 = T ^ 5 := by noncomm_ring
      _ = 1 := hT

end FifthRootUnity

section FivePotentPowerLaws

variable {A : Type*} [Ring A]

private theorem pow_five_shift {T : A} (hT : T ^ 5 = T) :
    T ^ 6 = T ^ 2 ∧ T ^ 7 = T ^ 3 ∧ T ^ 8 = T ^ 4 ∧ T ^ 9 = T := by
  have h6 : T ^ 6 = T ^ 2 := by
    calc T ^ 6 = T ^ 5 * T := by noncomm_ring
      _ = T * T := by rw [hT]
      _ = T ^ 2 := by noncomm_ring
  have h7 : T ^ 7 = T ^ 3 := by
    calc T ^ 7 = T ^ 6 * T := by noncomm_ring
      _ = T ^ 2 * T := by rw [h6]
      _ = T ^ 3 := by noncomm_ring
  have h8 : T ^ 8 = T ^ 4 := by
    calc T ^ 8 = T ^ 7 * T := by noncomm_ring
      _ = T ^ 3 * T := by rw [h7]
      _ = T ^ 4 := by noncomm_ring
  have h9 : T ^ 9 = T := by
    calc T ^ 9 = T ^ 8 * T := by noncomm_ring
      _ = T ^ 4 * T := by rw [h8]
      _ = T ^ 5 := by noncomm_ring
      _ = T := hT
  exact ⟨h6, h7, h8, h9⟩

end FivePotentPowerLaws

section PeirceReverseOrthogonality

variable {A : Type*} [Ring A]

/-- For three idempotents summing to one, pairwise left orthogonality implies
    the corresponding reverse products vanish as well. -/
private theorem threeIdempotents_reverseOrthogonal (p q r : A)
    (hp : p * p = p) (hq : q * q = q) (hsum : p + q + r = 1)
    (hpq : p * q = 0) (hqr : q * r = 0) :
    q * p = 0 ∧ r * q = 0 ∧ r * p = 0 := by
  have hqp : q * p = 0 := by
    have hleft : q * (p + q + r) = q := by rw [hsum, mul_one]
    calc
      q * p = q * (p + q + r) - q * q - q * r := by noncomm_ring
      _ = q - q - 0 := by rw [hleft, hq, hqr]
      _ = 0 := by noncomm_ring
  have hrq : r * q = 0 := by
    have hright : (p + q + r) * q = q := by rw [hsum, one_mul]
    calc
      r * q = (p + q + r) * q - p * q - q * q := by noncomm_ring
      _ = q - 0 - q := by rw [hright, hpq, hq]
      _ = 0 := by noncomm_ring
  have hrp : r * p = 0 := by
    have hright : (p + q + r) * p = p := by rw [hsum, one_mul]
    calc
      r * p = (p + q + r) * p - p * p - q * p := by noncomm_ring
      _ = p - p - 0 := by rw [hright, hp, hqp]
      _ = 0 := by noncomm_ring
  exact ⟨hqp, hrq, hrp⟩

end PeirceReverseOrthogonality

section OrthogonalPowerLemmas

variable {A : Type*} [Ring A]

/-- Positive powers of a two-term orthogonal sum split into the two powers. -/
private theorem ortho_sum_pow_two {X Y : A} (hXY : X * Y = 0) (hYX : Y * X = 0)
    {n : ℕ} (hn : 1 ≤ n) : (X + Y) ^ n = X ^ n + Y ^ n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => simp
  | succ r ih =>
      have hXYpow : X ^ (1 + r) * Y = 0 := by
        rw [show 1 + r = r + 1 by omega, pow_succ, mul_assoc, hXY, mul_zero]
      have hYXpow : Y ^ (1 + r) * X = 0 := by
        rw [show 1 + r = r + 1 by omega, pow_succ, mul_assoc, hYX, mul_zero]
      calc (X + Y) ^ (1 + (r + 1))
          = (X + Y) ^ (1 + r) * (X + Y) := by
              rw [show 1 + (r + 1) = (1 + r) + 1 by omega, pow_succ]
        _ = (X ^ (1 + r) + Y ^ (1 + r)) * (X + Y) := by rw [ih (by omega)]
        _ = X ^ (1 + r) * X + X ^ (1 + r) * Y +
              Y ^ (1 + r) * X + Y ^ (1 + r) * Y := by noncomm_ring
        _ = X ^ (1 + (r + 1)) + Y ^ (1 + (r + 1)) := by
              rw [hXYpow, hYXpow]
              simp only [zero_add, add_zero]
              rw [show 1 + (r + 1) = (1 + r) + 1 by omega,
                ← pow_succ, ← pow_succ]

/-- A three-term pairwise orthogonal sum has split positive powers. -/
private theorem ortho_sum_pow_three {X Y Z : A}
    (hXY : X * Y = 0) (hYX : Y * X = 0)
    (hXZ : X * Z = 0) (hZX : Z * X = 0)
    (hYZ : Y * Z = 0) (hZY : Z * Y = 0)
    {n : ℕ} (hn : 1 ≤ n) : (X + Y + Z) ^ n = X ^ n + Y ^ n + Z ^ n := by
  have hsumZ : (X + Y) * Z = 0 := by rw [add_mul, hXZ, hYZ, add_zero]
  have hZsum : Z * (X + Y) = 0 := by rw [mul_add, hZX, hZY, add_zero]
  rw [ortho_sum_pow_two hsumZ hZsum hn, ortho_sum_pow_two hXY hYX hn]

end OrthogonalPowerLemmas

section FivePotent

variable {A : Type*} [Ring A] [Invertible (2 : A)]

def peirceZero5 (T : A) : A := 1 - T ^ 4
def peirceTri5 (T : A) : A := ⅟(2 : A) * (T ^ 4 + T ^ 2)
def peirceAnti5 (T : A) : A := ⅟(2 : A) * (T ^ 4 - T ^ 2)

def tripotentPart (T : A) : A := ⅟(2 : A) * (T + T ^ 3)
def antitripotentPart (T : A) : A := ⅟(2 : A) * (T - T ^ 3)

omit [Invertible (2 : A)] in
/-- A fourth root of unity is also `5`-potent. -/
theorem fourthRoot_implies_fivePotent {T : A} (hT : T ^ 4 = 1) : T ^ 5 = T := by
  calc T ^ 5 = T ^ 4 * T := by noncomm_ring
    _ = T := by rw [hT, one_mul]

theorem peirceTri5_eq_peircePos4_of_fourthRoot {T : A} (hT : T ^ 4 = 1) :
    peirceTri5 T = peircePos4 T := by
  unfold peirceTri5 peircePos4
  rw [hT]

theorem peirceAnti5_eq_peirceNeg4_of_fourthRoot {T : A} (hT : T ^ 4 = 1) :
    peirceAnti5 T = peirceNeg4 T := by
  unfold peirceAnti5 peirceNeg4
  rw [hT]

theorem peirce_five_sum (T : A) :
    peirceZero5 T + peirceTri5 T + peirceAnti5 T = 1 := by
  unfold peirceZero5 peirceTri5 peirceAnti5
  calc (1 - T ^ 4) + ⅟(2 : A) * (T ^ 4 + T ^ 2) + ⅟(2 : A) * (T ^ 4 - T ^ 2)
      = (1 - T ^ 4) + (⅟(2 : A) * ((T ^ 4 + T ^ 2) + (T ^ 4 - T ^ 2))) := by
          rw [add_assoc, ← mul_add]
    _ = (1 - T ^ 4) + (⅟(2 : A) * ((2 : A) * T ^ 4)) := by
          congr 2; noncomm_ring
    _ = (1 - T ^ 4) + T ^ 4 := by
          rw [← mul_assoc, invOfTwo_mul_two, one_mul]
    _ = 1 := sub_add_cancel 1 (T ^ 4)

theorem tripotentPart_add_antitripotentPart (T : A) :
    tripotentPart T + antitripotentPart T = T := by
  unfold tripotentPart antitripotentPart
  calc ⅟(2 : A) * (T + T ^ 3) + ⅟(2 : A) * (T - T ^ 3)
      = ⅟(2 : A) * ((T + T ^ 3) + (T - T ^ 3)) := by rw [← mul_add]
    _ = ⅟(2 : A) * ((2 : A) * T) := by congr 1; noncomm_ring
    _ = T := by rw [← mul_assoc, invOfTwo_mul_two, one_mul]

omit [Invertible (2 : A)] in
theorem peirceZero5_idem {T : A} (hT : T ^ 5 = T) :
    peirceZero5 T * peirceZero5 T = peirceZero5 T := by
  unfold peirceZero5
  have h8 := (pow_five_shift hT).2.2.1
  calc (1 - T ^ 4) * (1 - T ^ 4)
      = 1 - T ^ 4 - T ^ 4 + T ^ 8 := by
          have : T ^ 4 * T ^ 4 = T ^ 8 := by noncomm_ring
          calc (1 - T ^ 4) * (1 - T ^ 4) = 1 - T ^ 4 - T ^ 4 + T ^ 4 * T ^ 4 := by noncomm_ring
            _ = 1 - T ^ 4 - T ^ 4 + T ^ 8 := by rw [this]
    _ = 1 - T ^ 4 := by rw [h8]; noncomm_ring

theorem peirceTri5_idem {T : A} (hT : T ^ 5 = T) :
    peirceTri5 T * peirceTri5 T = peirceTri5 T := by
  unfold peirceTri5
  obtain ⟨h6, _, h8, _⟩ := pow_five_shift hT
  have hpow : (T ^ 4 + T ^ 2) * (T ^ 4 + T ^ 2) = 2 * (T ^ 4 + T ^ 2) := by
    calc (T ^ 4 + T ^ 2) * (T ^ 4 + T ^ 2)
        = T ^ 8 + T ^ 6 + T ^ 6 + T ^ 4 := by
            have : T ^ 4 * T ^ 4 = T ^ 8 := by noncomm_ring
            have : T ^ 4 * T ^ 2 = T ^ 6 := by noncomm_ring
            have : T ^ 2 * T ^ 4 = T ^ 6 := by noncomm_ring
            have : T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
            noncomm_ring
      _ = 2 * (T ^ 4 + T ^ 2) := by rw [h8, h6]; noncomm_ring
  calc (⅟(2 : A) * (T ^ 4 + T ^ 2)) * (⅟(2 : A) * (T ^ 4 + T ^ 2))
      = ⅟(2 : A) * ((T ^ 4 + T ^ 2) * ⅟(2 : A)) * (T ^ 4 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((T ^ 4 + T ^ 2) * (T ^ 4 + T ^ 2)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * (2 * (T ^ 4 + T ^ 2)) := by rw [hpow]
    _ = ⅟(2 : A) * (⅟(2 : A) * 2) * (T ^ 4 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (T ^ 4 + T ^ 2) := by rw [invOfTwo_mul_two, mul_one]

theorem peirceAnti5_idem {T : A} (hT : T ^ 5 = T) :
    peirceAnti5 T * peirceAnti5 T = peirceAnti5 T := by
  unfold peirceAnti5
  obtain ⟨h6, _, h8, _⟩ := pow_five_shift hT
  have hpow : (T ^ 4 - T ^ 2) * (T ^ 4 - T ^ 2) = 2 * (T ^ 4 - T ^ 2) := by
    calc (T ^ 4 - T ^ 2) * (T ^ 4 - T ^ 2)
        = T ^ 8 - T ^ 6 - T ^ 6 + T ^ 4 := by
            have : T ^ 4 * T ^ 4 = T ^ 8 := by noncomm_ring
            have : T ^ 4 * T ^ 2 = T ^ 6 := by noncomm_ring
            have : T ^ 2 * T ^ 4 = T ^ 6 := by noncomm_ring
            have : T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
            noncomm_ring
      _ = 2 * (T ^ 4 - T ^ 2) := by rw [h8, h6]; noncomm_ring
  calc (⅟(2 : A) * (T ^ 4 - T ^ 2)) * (⅟(2 : A) * (T ^ 4 - T ^ 2))
      = ⅟(2 : A) * ((T ^ 4 - T ^ 2) * ⅟(2 : A)) * (T ^ 4 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((T ^ 4 - T ^ 2) * (T ^ 4 - T ^ 2)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * (2 * (T ^ 4 - T ^ 2)) := by rw [hpow]
    _ = ⅟(2 : A) * (⅟(2 : A) * 2) * (T ^ 4 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (T ^ 4 - T ^ 2) := by rw [invOfTwo_mul_two, mul_one]

theorem peirceTri5_mul_peirceAnti5 {T : A} (hT : T ^ 5 = T) :
    peirceTri5 T * peirceAnti5 T = 0 := by
  unfold peirceTri5 peirceAnti5
  have h8 := (pow_five_shift hT).2.2.1
  have hpow : (T ^ 4 + T ^ 2) * (T ^ 4 - T ^ 2) = 0 := by
    calc (T ^ 4 + T ^ 2) * (T ^ 4 - T ^ 2)
        = T ^ 8 - T ^ 4 := by
            have : T ^ 4 * T ^ 4 = T ^ 8 := by noncomm_ring
            have : T ^ 4 * T ^ 2 = T ^ 2 * T ^ 4 := by noncomm_ring
            have : T ^ 2 * T ^ 2 = T ^ 4 := by noncomm_ring
            noncomm_ring
      _ = 0 := by rw [h8, sub_self]
  calc (⅟(2 : A) * (T ^ 4 + T ^ 2)) * (⅟(2 : A) * (T ^ 4 - T ^ 2))
      = ⅟(2 : A) * ((T ^ 4 + T ^ 2) * ⅟(2 : A)) * (T ^ 4 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((T ^ 4 + T ^ 2) * (T ^ 4 - T ^ 2)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = 0 := by rw [hpow, mul_zero]

theorem peirceZero5_mul_peirceTri5 {T : A} (hT : T ^ 5 = T) :
    peirceZero5 T * peirceTri5 T = 0 := by
  unfold peirceZero5 peirceTri5
  obtain ⟨h6, _, h8, _⟩ := pow_five_shift hT
  have hpow : (1 - T ^ 4) * (T ^ 4 + T ^ 2) = 0 := by
    calc (1 - T ^ 4) * (T ^ 4 + T ^ 2)
        = T ^ 4 + T ^ 2 - T ^ 8 - T ^ 6 := by
            have : T ^ 4 * T ^ 4 = T ^ 8 := by noncomm_ring
            have : T ^ 4 * T ^ 2 = T ^ 6 := by noncomm_ring
            noncomm_ring
      _ = 0 := by rw [h8, h6]; noncomm_ring
  calc (1 - T ^ 4) * (⅟(2 : A) * (T ^ 4 + T ^ 2))
      = ((1 - T ^ 4) * ⅟(2 : A)) * (T ^ 4 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ((1 - T ^ 4) * (T ^ 4 + T ^ 2)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = 0 := by rw [hpow, mul_zero]

theorem peirceZero5_mul_peirceAnti5 {T : A} (hT : T ^ 5 = T) :
    peirceZero5 T * peirceAnti5 T = 0 := by
  unfold peirceZero5 peirceAnti5
  obtain ⟨h6, _, h8, _⟩ := pow_five_shift hT
  have hpow : (1 - T ^ 4) * (T ^ 4 - T ^ 2) = 0 := by
    calc (1 - T ^ 4) * (T ^ 4 - T ^ 2)
        = T ^ 4 - T ^ 2 - T ^ 8 + T ^ 6 := by
            have : T ^ 4 * T ^ 4 = T ^ 8 := by noncomm_ring
            have : T ^ 4 * T ^ 2 = T ^ 6 := by noncomm_ring
            noncomm_ring
      _ = 0 := by rw [h8, h6]; noncomm_ring
  calc (1 - T ^ 4) * (⅟(2 : A) * (T ^ 4 - T ^ 2))
      = ((1 - T ^ 4) * ⅟(2 : A)) * (T ^ 4 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ((1 - T ^ 4) * (T ^ 4 - T ^ 2)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = 0 := by rw [hpow, mul_zero]

theorem peirceTri5_mul_peirceZero5 {T : A} (hT : T ^ 5 = T) :
    peirceTri5 T * peirceZero5 T = 0 := by
  exact (threeIdempotents_reverseOrthogonal (peirceZero5 T) (peirceTri5 T)
    (peirceAnti5 T) (peirceZero5_idem hT) (peirceTri5_idem hT)
    (peirce_five_sum T) (peirceZero5_mul_peirceTri5 hT)
    (peirceTri5_mul_peirceAnti5 hT)).1

theorem peirceAnti5_mul_peirceTri5 {T : A} (hT : T ^ 5 = T) :
    peirceAnti5 T * peirceTri5 T = 0 := by
  exact (threeIdempotents_reverseOrthogonal (peirceZero5 T) (peirceTri5 T)
    (peirceAnti5 T) (peirceZero5_idem hT) (peirceTri5_idem hT)
    (peirce_five_sum T) (peirceZero5_mul_peirceTri5 hT)
    (peirceTri5_mul_peirceAnti5 hT)).2.1

theorem peirceAnti5_mul_peirceZero5 {T : A} (hT : T ^ 5 = T) :
    peirceAnti5 T * peirceZero5 T = 0 := by
  exact (threeIdempotents_reverseOrthogonal (peirceZero5 T) (peirceTri5 T)
    (peirceAnti5 T) (peirceZero5_idem hT) (peirceTri5_idem hT)
    (peirce_five_sum T) (peirceZero5_mul_peirceTri5 hT)
    (peirceTri5_mul_peirceAnti5 hT)).2.2

theorem tripotentPart_eq_mul_peirceTri5 {T : A} (hT : T ^ 5 = T) :
    tripotentPart T = T * peirceTri5 T := by
  unfold tripotentPart peirceTri5
  rw [← mul_assoc, ← invOfTwo_commute, mul_assoc]
  congr 1
  calc T + T ^ 3 = T ^ 5 + T ^ 3 := by rw [hT]
    _ = T * (T ^ 4 + T ^ 2) := by noncomm_ring

theorem antitripotentPart_eq_mul_peirceAnti5 {T : A} (hT : T ^ 5 = T) :
    antitripotentPart T = T * peirceAnti5 T := by
  unfold antitripotentPart peirceAnti5
  rw [← mul_assoc, ← invOfTwo_commute, mul_assoc]
  congr 1
  calc T - T ^ 3 = T ^ 5 - T ^ 3 := by rw [hT]
    _ = T * (T ^ 4 - T ^ 2) := by noncomm_ring

theorem tripotentPart_eq_paraComplexPart4_of_fourthRoot {T : A} (hT : T ^ 4 = 1) :
    tripotentPart T = paraComplexPart4 T := by
  rw [tripotentPart_eq_mul_peirceTri5 (fourthRoot_implies_fivePotent hT),
    peirceTri5_eq_peircePos4_of_fourthRoot hT]
  rfl

theorem antitripotentPart_eq_complexPart4_of_fourthRoot {T : A} (hT : T ^ 4 = 1) :
    antitripotentPart T = complexPart4 T := by
  rw [antitripotentPart_eq_mul_peirceAnti5 (fourthRoot_implies_fivePotent hT),
    peirceAnti5_eq_peirceNeg4_of_fourthRoot hT]
  rfl

private theorem invOfTwo_cube_mul_four (x : A) :
    (⅟(2 : A) * x) ^ 3 = ⅟(2 : A) * ⅟(2 : A) * ⅟(2 : A) * x ^ 3 := by
  have h1 : x * ⅟(2 : A) = ⅟(2 : A) * x := (invOfTwo_commute x).symm
  have h2 : x ^ 2 * ⅟(2 : A) = ⅟(2 : A) * x ^ 2 := (invOfTwo_commute (x ^ 2)).symm
  calc (⅟(2 : A) * x) ^ 3
      = (⅟(2 : A) * x) * (⅟(2 : A) * x) * (⅟(2 : A) * x) := by noncomm_ring
    _ = ⅟(2 : A) * (x * ⅟(2 : A)) * x * ⅟(2 : A) * x := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * (x ^ 2 * ⅟(2 : A)) * x := by
          rw [h1, sq]; simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * ⅟(2 : A) * x ^ 3 := by
          rw [h2]; simp only [mul_assoc, pow_succ]

theorem tripotentPart_cube {T : A} (hT : T ^ 5 = T) :
    tripotentPart T ^ 3 = tripotentPart T := by
  unfold tripotentPart
  rw [invOfTwo_cube_mul_four]
  obtain ⟨_, h7, _, h9⟩ := pow_five_shift hT
  have hcube : (T + T ^ 3) ^ 3 = 4 * (T + T ^ 3) := by
    calc (T + T ^ 3) ^ 3
        = T ^ 3 + 3 * T ^ 5 + 3 * T ^ 7 + T ^ 9 := by noncomm_ring
      _ = T ^ 3 + 3 * T + 3 * T ^ 3 + T := by rw [hT, h7, h9]
      _ = 4 * (T + T ^ 3) := by noncomm_ring
  rw [hcube]
  have h4 : (4 : A) = 2 * 2 := by norm_num
  rw [h4]
  calc ⅟(2 : A) * ⅟(2 : A) * ⅟(2 : A) * ((2 : A) * 2 * (T + T ^ 3))
      = ⅟(2 : A) * ⅟(2 : A) * (⅟(2 : A) * 2) * 2 * (T + T ^ 3) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (T + T ^ 3) := by
          rw [invOfTwo_mul_two, mul_one, mul_assoc (⅟(2 : A)) (⅟(2 : A)) 2,
            invOfTwo_mul_two, mul_one]

theorem antitripotentPart_cube {T : A} (hT : T ^ 5 = T) :
    antitripotentPart T ^ 3 = -antitripotentPart T := by
  unfold antitripotentPart
  rw [invOfTwo_cube_mul_four]
  obtain ⟨_, h7, _, h9⟩ := pow_five_shift hT
  have hcube : (T - T ^ 3) ^ 3 = -(4 * (T - T ^ 3)) := by
    calc (T - T ^ 3) ^ 3
        = T ^ 3 - 3 * T ^ 5 + 3 * T ^ 7 - T ^ 9 := by noncomm_ring
      _ = T ^ 3 - 3 * T + 3 * T ^ 3 - T := by rw [hT, h7, h9]
      _ = -(4 * (T - T ^ 3)) := by noncomm_ring
  rw [hcube, mul_neg]
  congr 1
  have h4 : (4 : A) = 2 * 2 := by norm_num
  rw [h4]
  calc ⅟(2 : A) * ⅟(2 : A) * ⅟(2 : A) * ((2 : A) * 2 * (T - T ^ 3))
      = ⅟(2 : A) * ⅟(2 : A) * (⅟(2 : A) * 2) * 2 * (T - T ^ 3) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (T - T ^ 3) := by
          rw [invOfTwo_mul_two, mul_one, mul_assoc (⅟(2 : A)) (⅟(2 : A)) 2,
            invOfTwo_mul_two, mul_one]

private theorem invOfTwo_square_mul (x : A) :
    (⅟(2 : A) * x) ^ 2 = ⅟(2 : A) * ⅟(2 : A) * x ^ 2 := by
  have hcomm : x * ⅟(2 : A) = ⅟(2 : A) * x := (invOfTwo_commute x).symm
  calc
    (⅟(2 : A) * x) ^ 2 = (⅟(2 : A) * x) * (⅟(2 : A) * x) := by rw [pow_two]
    _ = ⅟(2 : A) * (x * ⅟(2 : A)) * x := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (⅟(2 : A) * x) * x := by rw [hcomm]
    _ = ⅟(2 : A) * ⅟(2 : A) * x ^ 2 := by rw [pow_two]; simp only [mul_assoc]

theorem tripotentPart_sq {T : A} (hT : T ^ 5 = T) :
    tripotentPart T ^ 2 = peirceTri5 T := by
  unfold tripotentPart peirceTri5
  have h6 := (pow_five_shift hT).1
  have hpoly : (T + T ^ 3) ^ 2 = 2 * (T ^ 4 + T ^ 2) := by
    calc
      (T + T ^ 3) ^ 2 = T ^ 2 + T ^ 4 + T ^ 4 + T ^ 6 := by noncomm_ring
      _ = 2 * (T ^ 4 + T ^ 2) := by rw [h6]; noncomm_ring
  rw [invOfTwo_square_mul, hpoly]
  calc
    ⅟(2 : A) * ⅟(2 : A) * (2 * (T ^ 4 + T ^ 2))
        = ⅟(2 : A) * (⅟(2 : A) * 2) * (T ^ 4 + T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (T ^ 4 + T ^ 2) := by rw [invOfTwo_mul_two, mul_one]

theorem antitripotentPart_sq {T : A} (hT : T ^ 5 = T) :
    antitripotentPart T ^ 2 = -peirceAnti5 T := by
  unfold antitripotentPart peirceAnti5
  have h6 := (pow_five_shift hT).1
  have hpoly : (T - T ^ 3) ^ 2 = -(2 * (T ^ 4 - T ^ 2)) := by
    calc
      (T - T ^ 3) ^ 2 = T ^ 2 - T ^ 4 - T ^ 4 + T ^ 6 := by noncomm_ring
      _ = -(2 * (T ^ 4 - T ^ 2)) := by rw [h6]; noncomm_ring
  rw [invOfTwo_square_mul, hpoly, mul_neg]
  congr 1
  calc
    ⅟(2 : A) * ⅟(2 : A) * (2 * (T ^ 4 - T ^ 2))
        = ⅟(2 : A) * (⅟(2 : A) * 2) * (T ^ 4 - T ^ 2) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (T ^ 4 - T ^ 2) := by rw [invOfTwo_mul_two, mul_one]

theorem tripotentPart_mul_antitripotentPart {T : A} (hT : T ^ 5 = T) :
    tripotentPart T * antitripotentPart T = 0 := by
  unfold tripotentPart antitripotentPart
  have h6 := (pow_five_shift hT).1
  have hprod : (T + T ^ 3) * (T - T ^ 3) = 0 := by
    calc (T + T ^ 3) * (T - T ^ 3) = T ^ 2 - T ^ 6 := by noncomm_ring
      _ = 0 := by rw [h6, sub_self]
  calc (⅟(2 : A) * (T + T ^ 3)) * (⅟(2 : A) * (T - T ^ 3))
      = ⅟(2 : A) * ((T + T ^ 3) * ⅟(2 : A)) * (T - T ^ 3) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((T + T ^ 3) * (T - T ^ 3)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = 0 := by rw [hprod, mul_zero]

theorem antitripotentPart_mul_tripotentPart {T : A} (hT : T ^ 5 = T) :
    antitripotentPart T * tripotentPart T = 0 := by
  unfold tripotentPart antitripotentPart
  have h6 := (pow_five_shift hT).1
  have hprod : (T - T ^ 3) * (T + T ^ 3) = 0 := by
    calc (T - T ^ 3) * (T + T ^ 3) = T ^ 2 - T ^ 6 := by noncomm_ring
      _ = 0 := by rw [h6, sub_self]
  calc (⅟(2 : A) * (T - T ^ 3)) * (⅟(2 : A) * (T + T ^ 3))
      = ⅟(2 : A) * ((T - T ^ 3) * ⅟(2 : A)) * (T + T ^ 3) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * ⅟(2 : A) * ((T - T ^ 3) * (T + T ^ 3)) := by
          rw [← invOfTwo_commute]; simp only [mul_assoc]
    _ = 0 := by rw [hprod, mul_zero]

theorem drazin5_eq_tripotent_sub_antitripotent (T : A) :
    T ^ 3 = tripotentPart T - antitripotentPart T := by
  unfold tripotentPart antitripotentPart
  calc T ^ 3
      = ⅟(2 : A) * ((2 : A) * T ^ 3) := by rw [← mul_assoc, invOfTwo_mul_two, one_mul]
    _ = ⅟(2 : A) * ((T + T ^ 3) - (T - T ^ 3)) := by congr 1; noncomm_ring
    _ = ⅟(2 : A) * (T + T ^ 3) - ⅟(2 : A) * (T - T ^ 3) := by rw [mul_sub]

/-- A `5`-potent element is exactly a sum of orthogonal tripotent and
    anti-tripotent components. -/
theorem fivePotent_iff_orthogonal_tripotent_antitripotent (T : A) :
    T ^ 5 = T ↔
      ∃ U V : A, T = U + V ∧ U * V = 0 ∧ V * U = 0 ∧
        U ^ 3 = U ∧ V ^ 3 = -V := by
  constructor
  · intro hT
    exact ⟨tripotentPart T, antitripotentPart T,
      (tripotentPart_add_antitripotentPart T).symm,
      tripotentPart_mul_antitripotentPart hT,
      antitripotentPart_mul_tripotentPart hT,
      tripotentPart_cube hT, antitripotentPart_cube hT⟩
  · rintro ⟨U, V, rfl, hUV, hVU, hU, hV⟩
    have hU5 : U ^ 5 = U := by
      calc U ^ 5 = U ^ 3 * U ^ 2 := by rw [← pow_add]
        _ = U * U ^ 2 := by rw [hU]
        _ = U ^ 3 := (pow_succ' U 2).symm
        _ = U := hU
    have hV5 : V ^ 5 = V := by
      calc V ^ 5 = V ^ 3 * V ^ 2 := by rw [← pow_add]
        _ = (-V) * V ^ 2 := by rw [hV]
        _ = -(V * V ^ 2) := neg_mul _ _
        _ = -(V ^ 3) := by rw [← pow_succ']
        _ = -(-V) := by rw [hV]
        _ = V := neg_neg V
    rw [ortho_sum_pow_two hUV hVU (n := 5) (by omega), hU5, hV5]

end FivePotent

section FivePotentDrazin

variable {A : Type*} [Ring A]

/-- A `5`-potent element has Drazin inverse `T^3` at index one. -/
theorem fivePotent_drazinInverse {T : A} (hT : T ^ 5 = T) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse T (T ^ 3) 1 := by
  apply InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk
  · noncomm_ring
  · have h7 := (pow_five_shift hT).2.1
    calc
      T ^ 3 * T * T ^ 3 = T ^ 7 := by noncomm_ring
      _ = T ^ 3 := h7
  · rw [show (1 + 1 : ℕ) = 2 from rfl, pow_one]
    calc
      T ^ 2 * T ^ 3 = T ^ 5 := by noncomm_ring
      _ = T := hT

/-- The Drazin core projection of `T^3` is `T^4`. -/
theorem fivePotent_drazinProjection_eq (T : A) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T (T ^ 3) = T ^ 4 := by
  change T * T ^ 3 = T ^ 4
  noncomm_ring

/-- The `5`-potent element lies entirely in its Drazin core; the complementary
    radical projection annihilates it on both sides. -/
theorem fivePotent_core_eq_self {T : A} (hT : T ^ 5 = T) :
    T * InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T (T ^ 3) = T := by
  rw [fivePotent_drazinProjection_eq T]
  calc T * T ^ 4 = T ^ 5 := by noncomm_ring
    _ = T := hT

theorem fivePotent_right_radical_eq_zero {T : A} (hT : T ^ 5 = T) :
    T * (1 - InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T (T ^ 3)) = 0 := by
  rw [fivePotent_drazinProjection_eq T]
  calc T * (1 - T ^ 4) = T - T ^ 5 := by noncomm_ring
    _ = 0 := by rw [hT, sub_self]

theorem fivePotent_left_radical_eq_zero {T : A} (hT : T ^ 5 = T) :
    (1 - InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection T (T ^ 3)) * T = 0 := by
  rw [fivePotent_drazinProjection_eq T]
  calc (1 - T ^ 4) * T = T - T ^ 5 := by noncomm_ring
    _ = 0 := by rw [hT, sub_self]

end FivePotentDrazin

section TripotentPeriodicity

variable {A : Type*} [Ring A]

private theorem tripotent_pow_add_four {T : A} (hT : T ^ 3 = T)
    {k : ℕ} (hk : 1 ≤ k) : T ^ (k + 4) = T ^ k := by
  have h5 : T ^ 5 = T := by
    calc T ^ 5 = T ^ 3 * T ^ 2 := by rw [← pow_add]
      _ = T * T ^ 2 := by rw [hT]
      _ = T ^ 3 := (pow_succ' T 2).symm
      _ = T := hT
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr]
  calc T ^ (1 + r + 4) = T ^ (5 + r) := by congr 1 <;> omega
    _ = T ^ 5 * T ^ r := pow_add _ _ _
    _ = T * T ^ r := by rw [h5]
    _ = T ^ (1 + r) := by
          rw [show 1 + r = r + 1 by omega]
          exact (pow_succ' T r).symm

private theorem antitripotent_pow_add_four {T : A} (hT : T ^ 3 = -T)
    {k : ℕ} (hk : 1 ≤ k) : T ^ (k + 4) = T ^ k := by
  have h5 : T ^ 5 = T := by
    calc T ^ 5 = T ^ 3 * T ^ 2 := by rw [← pow_add]
      _ = (-T) * T ^ 2 := by rw [hT]
      _ = -(T * T ^ 2) := neg_mul _ _
      _ = -(T ^ 3) := by rw [← pow_succ']
      _ = -(-T) := by rw [hT]
      _ = T := neg_neg T
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  rw [hr]
  calc T ^ (1 + r + 4) = T ^ (5 + r) := by congr 1 <;> omega
    _ = T ^ 5 * T ^ r := pow_add _ _ _
    _ = T * T ^ r := by rw [h5]
    _ = T ^ (1 + r) := by
          rw [show 1 + r = r + 1 by omega]
          exact (pow_succ' T r).symm

end TripotentPeriodicity

section DrazinPeriodic4

variable {A : Type*} [Ring A]

theorem periodic4_pow_add_four_mul {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    ∀ m n : ℕ, T ^ (k + n + 4 * m) = T ^ (k + n) := by
  intro m
  induction m with
  | zero => intro n; simp
  | succ m ih =>
    intro n
    have hstep : T ^ (k + n + 4 * (m + 1)) = T ^ (k + (n + 4) + 4 * m) := by
      congr 1; omega
    rw [hstep, ih (n + 4)]
    have hadd : T ^ (k + (n + 4)) = T ^ (k + 4) * T ^ n := by
      rw [← pow_add]; congr 1; omega
    rw [hadd, hT, ← pow_add]

def coreProj (k : ℕ) (T : A) : A := T ^ (4 * (k + 1))
def radProj (k : ℕ) (T : A) : A := 1 - coreProj k T
def radPart (k : ℕ) (T : A) : A := T * radProj k T
def corePart (k : ℕ) (T : A) : A := T * coreProj k T
def drazinInvPeriodic (k : ℕ) (T : A) : A := T ^ (4 * (k + 1) + 3)

/-- If the complementary Drazin projector vanishes, periodicity by four reduces
to an actual fourth root of unity. -/
theorem radProj_eq_zero_implies_fourthRoot {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) (hrad : radProj k T = 0) : T ^ 4 = 1 := by
  have hcore : coreProj k T = 1 := by
    have h := hrad
    unfold radProj at h
    exact (sub_eq_zero.mp h).symm
  have hcore_pow : T ^ (4 * (k + 1)) = 1 := by
    simpa [coreProj] using hcore
  have hperiod : T ^ (4 * (k + 1) + 4) = T ^ (4 * (k + 1)) := by
    have h := periodic4_pow_add_four_mul hT 1 (3 * k + 4)
    convert h using 1 <;> congr 1 <;> omega
  calc T ^ 4
      = 1 * T ^ 4 := (one_mul _).symm
    _ = T ^ (4 * (k + 1)) * T ^ 4 := by rw [← hcore_pow]
    _ = T ^ (4 * (k + 1) + 4) := (pow_add _ _ _).symm
    _ = T ^ (4 * (k + 1)) := hperiod
    _ = 1 := hcore_pow

/-- Under period-four, the nilpotent projector vanishes exactly when the
operator is a fourth root of unity. -/
theorem radProj_eq_zero_iff_fourthRoot {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) : radProj k T = 0 ↔ T ^ 4 = 1 := by
  constructor
  · exact radProj_eq_zero_implies_fourthRoot hT
  · intro h4
    have hcore : T ^ (4 * (k + 1)) = 1 := by
      calc T ^ (4 * (k + 1)) = (T ^ 4) ^ (k + 1) := pow_mul T 4 (k + 1)
        _ = 1 := by rw [h4, one_pow]
    unfold radProj coreProj
    rw [hcore, sub_self]

theorem coreProj_idem {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    coreProj k T * coreProj k T = coreProj k T := by
  unfold coreProj
  rw [← pow_add]
  have h1 : 4 * (k + 1) + 4 * (k + 1) = k + (3 * k + 4) + 4 * (k + 1) := by omega
  have h2 : 4 * (k + 1) = k + (3 * k + 4) := by omega
  rw [h1, periodic4_pow_add_four_mul hT (k + 1) (3 * k + 4), ← h2]

theorem radProj_idem {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    radProj k T * radProj k T = radProj k T := by
  unfold radProj
  have hp := coreProj_idem hT
  calc
    (1 - coreProj k T) * (1 - coreProj k T)
        = 1 - coreProj k T - coreProj k T + coreProj k T * coreProj k T := by noncomm_ring
    _ = 1 - coreProj k T := by rw [hp]; noncomm_ring

theorem coreProj_mul_radProj {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) : coreProj k T * radProj k T = 0 := by
  unfold radProj
  rw [mul_sub, mul_one, coreProj_idem hT, sub_self]

theorem radProj_mul_coreProj {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) : radProj k T * coreProj k T = 0 := by
  unfold radProj
  rw [sub_mul, one_mul, coreProj_idem hT, sub_self]

theorem coreProj_add_radProj (k : ℕ) (T : A) :
    coreProj k T + radProj k T = 1 := by
  unfold radProj
  calc
    coreProj k T + (1 - coreProj k T) = (1 - coreProj k T) + coreProj k T := by noncomm_ring
    _ = 1 := sub_add_cancel 1 (coreProj k T)

theorem coreProj_commute_T (k : ℕ) (T : A) :
    T * coreProj k T = coreProj k T * T := by
  unfold coreProj
  exact (Commute.pow_self T (4 * (k + 1))).symm.eq

theorem corePart_fivePotent {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    corePart k T ^ 5 = corePart k T := by
  unfold corePart coreProj
  have hc : T * T ^ (4 * (k + 1)) = T ^ (4 * (k + 1) + 1) := (pow_succ' T _).symm
  rw [hc, ← pow_mul]
  have h1 : (4 * (k + 1) + 1) * 5 = k + (3 * k + 5) + 4 * (4 * (k + 1) + 1) := by omega
  have h2 : 4 * (k + 1) + 1 = k + (3 * k + 5) := by omega
  rw [h1, periodic4_pow_add_four_mul hT (4 * (k + 1) + 1) (3 * k + 5), ← h2]

theorem radPart_nilpotent {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    radPart k T ^ max k 1 = 0 := by
  unfold radPart radProj coreProj
  have hcomm : Commute T (1 - T ^ (4 * (k + 1))) :=
    (Commute.one_right T).sub_right (Commute.pow_self T (4 * (k + 1))).symm
  rw [hcomm.mul_pow]
  have hidem : (1 - T ^ (4 * (k + 1))) * (1 - T ^ (4 * (k + 1))) = 1 - T ^ (4 * (k + 1)) :=
    coreProj_idem hT |> fun h => by
      unfold coreProj at h
      calc (1 - T ^ (4 * (k + 1))) * (1 - T ^ (4 * (k + 1)))
          = 1 - T ^ (4 * (k + 1)) - T ^ (4 * (k + 1)) + T ^ (4 * (k + 1)) * T ^ (4 * (k + 1)) := by
              noncomm_ring
        _ = 1 - T ^ (4 * (k + 1)) := by rw [h]; noncomm_ring
  have hpow_idem : ∀ m : ℕ, 1 ≤ m → (1 - T ^ (4 * (k + 1))) ^ m = 1 - T ^ (4 * (k + 1)) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [pow_succ, ih (by omega), hidem]
  rw [hpow_idem (max k 1) (le_max_right k 1)]
  cases k with
  | zero =>
    simp only [Nat.max_eq_right, zero_le, pow_one, zero_add, mul_one, pow_zero] at hT ⊢
    rw [hT, sub_self, mul_zero]
  | succ k' =>
    have hmax : max (k' + 1) 1 = k' + 1 := Nat.max_eq_left (Nat.succ_pos k')
    rw [hmax, mul_sub, mul_one, ← pow_add]
    have heq : (k' + 1) + 4 * ((k' + 1) + 1) = (k' + 1) + 0 + 4 * ((k' + 1) + 1) := by omega
    rw [heq, periodic4_pow_add_four_mul hT ((k' + 1) + 1) 0, add_zero, sub_self]

theorem corePart_add_radPart (k : ℕ) (T : A) :
    corePart k T + radPart k T = T := by
  unfold corePart radPart radProj
  rw [← mul_add, add_sub_cancel, mul_one]

theorem corePart_mul_radPart {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) : corePart k T * radPart k T = 0 := by
  unfold corePart radPart
  calc
    (T * coreProj k T) * (T * radProj k T)
        = T * (coreProj k T * T) * radProj k T := by simp only [mul_assoc]
    _ = T * (T * coreProj k T) * radProj k T := by rw [← coreProj_commute_T]
    _ = T * T * (coreProj k T * radProj k T) := by simp only [mul_assoc]
    _ = 0 := by rw [coreProj_mul_radProj hT, mul_zero]

theorem radPart_mul_corePart {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) : radPart k T * corePart k T = 0 := by
  unfold radPart corePart
  have hqT : T * radProj k T = radProj k T * T := by
    unfold radProj
    calc
      T * (1 - coreProj k T) = T - T * coreProj k T := by rw [mul_sub, mul_one]
      _ = T - coreProj k T * T := by rw [coreProj_commute_T]
      _ = (1 - coreProj k T) * T := by rw [sub_mul, one_mul]
  calc
    (T * radProj k T) * (T * coreProj k T)
        = T * (radProj k T * T) * coreProj k T := by simp only [mul_assoc]
    _ = T * (T * radProj k T) * coreProj k T := by rw [← hqT]
    _ = T * T * (radProj k T * coreProj k T) := by simp only [mul_assoc]
    _ = 0 := by rw [radProj_mul_coreProj hT, mul_zero]

theorem drazinInvPeriodic_commute (k : ℕ) (T : A) :
    T * drazinInvPeriodic k T = drazinInvPeriodic k T * T := by
  unfold drazinInvPeriodic
  rw [← pow_succ', ← pow_succ]

theorem mul_drazinInvPeriodic_eq_coreProj {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    T * drazinInvPeriodic k T = coreProj k T := by
  unfold drazinInvPeriodic coreProj
  rw [← pow_succ']
  have h1 : 4 * (k + 1) + 3 + 1 = k + (3 * k + 4) + 4 * 1 := by omega
  have h2 : 4 * (k + 1) = k + (3 * k + 4) := by omega
  rw [h1, periodic4_pow_add_four_mul hT 1 (3 * k + 4), ← h2]

theorem drazinInvPeriodic_mul_self {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    drazinInvPeriodic k T * T * drazinInvPeriodic k T = drazinInvPeriodic k T := by
  rw [mul_assoc, mul_drazinInvPeriodic_eq_coreProj hT]
  unfold drazinInvPeriodic coreProj
  rw [← pow_add]
  have h1 : (4 * (k + 1) + 3) + 4 * (k + 1) = k + (3 * k + 7) + 4 * (k + 1) := by omega
  have h2 : 4 * (k + 1) + 3 = k + (3 * k + 7) := by omega
  rw [h1, periodic4_pow_add_four_mul hT (k + 1) (3 * k + 7), ← h2]

theorem drazinInvPeriodic_power {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    T ^ (k + 1) * drazinInvPeriodic k T = T ^ k := by
  unfold drazinInvPeriodic
  rw [← pow_add]
  have hExp : (k + 1) + (4 * (k + 1) + 3) = k + 4 * (k + 2) := by omega
  rw [hExp]
  calc
    T ^ (k + 4 * (k + 2)) = T ^ (k + 0 + 4 * (k + 2)) := by congr 1
    _ = T ^ (k + 0) := periodic4_pow_add_four_mul hT (k + 2) 0
    _ = T ^ k := by simp

/-- The explicit periodic power satisfies all three canonical Drazin equations. -/
theorem drazinInvPeriodic_isDrazinInverse {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse T (drazinInvPeriodic k T) k := by
  apply InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk
  · exact drazinInvPeriodic_commute k T
  · exact drazinInvPeriodic_mul_self hT
  · exact drazinInvPeriodic_power hT

theorem drazinInvPeriodic_eq_tripotent_sub_antitripotent [Invertible (2 : A)]
    {T : A} {k : ℕ} (hT : T ^ (k + 4) = T ^ k) :
    drazinInvPeriodic k T =
      tripotentPart (corePart k T) - antitripotentPart (corePart k T) := by
  rw [← drazin5_eq_tripotent_sub_antitripotent (corePart k T)]
  unfold corePart coreProj drazinInvPeriodic
  have hc : T * T ^ (4 * (k + 1)) = T ^ (4 * (k + 1) + 1) := (pow_succ' T _).symm
  rw [hc, ← pow_mul]
  have h1 : (4 * (k + 1) + 1) * 3 = k + (3 * k + 7) + 4 * (2 * (k + 1)) := by omega
  have h2 : 4 * (k + 1) + 3 = k + (3 * k + 7) := by omega
  rw [h1, periodic4_pow_add_four_mul hT (2 * (k + 1)) (3 * k + 7), ← h2]

theorem drazinInvPeriodic_eq_four_k_add_three {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) : drazinInvPeriodic k T = T ^ (4 * k + 3) := by
  unfold drazinInvPeriodic
  have hperiod := periodic4_pow_add_four_mul hT 1 (3 * k + 3)
  have hleft : 4 * (k + 1) + 3 = k + (3 * k + 3) + 4 * 1 := by omega
  have hright : k + (3 * k + 3) = 4 * k + 3 := by omega
  calc T ^ (4 * (k + 1) + 3)
      = T ^ (k + (3 * k + 3) + 4 * 1) := by rw [hleft]
    _ = T ^ (k + (3 * k + 3)) := hperiod
    _ = T ^ (4 * k + 3) := by rw [hright]

theorem drazinInvPeriodic_component_formula [Invertible (2 : A)] {T : A} {k : ℕ}
    (hT : T ^ (k + 4) = T ^ k) :
    drazinInvPeriodic k T =
        tripotentPart (corePart k T) - antitripotentPart (corePart k T) ∧
      drazinInvPeriodic k T = T ^ (4 * k + 3) :=
  ⟨drazinInvPeriodic_eq_tripotent_sub_antitripotent hT,
    drazinInvPeriodic_eq_four_k_add_three hT⟩

theorem drazinInvPeriodic_unique {T X : A} {k ℓ : ℕ}
    (hT : T ^ (k + 4) = T ^ k)
    (hX : InfoGeometry.Canonical.Drazin.IsDrazinInverse T X ℓ) :
    X = drazinInvPeriodic k T := by
  exact InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique_of_indices
    hX (drazinInvPeriodic_isDrazinInverse hT)

private theorem half_plus_mul_zero_of_cubic_annihilation [Invertible (2 : A)]
    (C N : A) (hCN : C * N = 0) (hC3N : C ^ 3 * N = 0) :
    (⅟(2 : A) * (C + C ^ 3)) * N = 0 := by
  calc (⅟(2 : A) * (C + C ^ 3)) * N
      = ⅟(2 : A) * ((C + C ^ 3) * N) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (C * N + C ^ 3 * N) := by rw [add_mul]
    _ = 0 := by rw [hCN, hC3N]; simp

private theorem half_plus_zero_mul_of_cubic_annihilation [Invertible (2 : A)]
    (N C : A) (hNC : N * C = 0) (hNC3 : N * C ^ 3 = 0) :
    N * (⅟(2 : A) * (C + C ^ 3)) = 0 := by
  calc N * (⅟(2 : A) * (C + C ^ 3))
      = (N * ⅟(2 : A)) * (C + C ^ 3) := by simp only [mul_assoc]
    _ = (⅟(2 : A) * N) * (C + C ^ 3) := by rw [← invOfTwo_commute N]
    _ = ⅟(2 : A) * (N * (C + C ^ 3)) := by simp only [mul_assoc]
    _ = 0 := by rw [mul_add, hNC, hNC3]; simp

private theorem half_minus_mul_zero_of_cubic_annihilation [Invertible (2 : A)]
    (C N : A) (hCN : C * N = 0) (hC3N : C ^ 3 * N = 0) :
    (⅟(2 : A) * (C - C ^ 3)) * N = 0 := by
  calc (⅟(2 : A) * (C - C ^ 3)) * N
      = ⅟(2 : A) * ((C - C ^ 3) * N) := by simp only [mul_assoc]
    _ = ⅟(2 : A) * (C * N - C ^ 3 * N) := by rw [sub_mul]
    _ = 0 := by rw [hCN, hC3N, sub_self, mul_zero]

private theorem half_minus_zero_mul_of_cubic_annihilation [Invertible (2 : A)]
    (N C : A) (hNC : N * C = 0) (hNC3 : N * C ^ 3 = 0) :
    N * (⅟(2 : A) * (C - C ^ 3)) = 0 := by
  calc N * (⅟(2 : A) * (C - C ^ 3))
      = (N * ⅟(2 : A)) * (C - C ^ 3) := by simp only [mul_assoc]
    _ = (⅟(2 : A) * N) * (C - C ^ 3) := by rw [← invOfTwo_commute N]
    _ = ⅟(2 : A) * (N * (C - C ^ 3)) := by simp only [mul_assoc]
    _ = 0 := by rw [mul_sub, hNC, hNC3, sub_self, mul_zero]

/-- For positive `k`, periodicity by four is equivalent to a pairwise
    orthogonal tripotent, anti-tripotent, and nilpotent decomposition. -/
theorem periodic4_iff_tripotent_antitripotent_nilpotent [Invertible (2 : A)]
    (T : A) (k : ℕ) (hk : 1 ≤ k) :
    T ^ (k + 4) = T ^ k ↔
      ∃ U V N : A,
        T = U + V + N ∧
        U * V = 0 ∧ V * U = 0 ∧
        U * N = 0 ∧ N * U = 0 ∧
        V * N = 0 ∧ N * V = 0 ∧
        U ^ 3 = U ∧ V ^ 3 = -V ∧ N ^ k = 0 := by
  constructor
  · intro hT
    let C := corePart k T
    let N := radPart k T
    have hC5 : C ^ 5 = C := corePart_fivePotent hT
    have hCN : C * N = 0 := corePart_mul_radPart hT
    have hNC : N * C = 0 := radPart_mul_corePart hT
    have hC3N : C ^ 3 * N = 0 := by
      calc C ^ 3 * N = C ^ 2 * (C * N) := by noncomm_ring
        _ = 0 := by rw [hCN, mul_zero]
    have hNC3 : N * C ^ 3 = 0 := by
      calc N * C ^ 3 = (N * C) * C ^ 2 := by noncomm_ring
        _ = 0 := by rw [hNC, zero_mul]
    have hrad : N ^ k = 0 := by
      have h := radPart_nilpotent hT
      rw [Nat.max_eq_left hk] at h
      exact h
    refine ⟨tripotentPart C, antitripotentPart C, N, ?_,
      tripotentPart_mul_antitripotentPart hC5,
      antitripotentPart_mul_tripotentPart hC5,
      half_plus_mul_zero_of_cubic_annihilation C N hCN hC3N,
      half_plus_zero_mul_of_cubic_annihilation N C hNC hNC3,
      half_minus_mul_zero_of_cubic_annihilation C N hCN hC3N,
      half_minus_zero_mul_of_cubic_annihilation N C hNC hNC3,
      tripotentPart_cube hC5, antitripotentPart_cube hC5, hrad⟩
    calc T = C + N := (corePart_add_radPart k T).symm
      _ = tripotentPart C + antitripotentPart C + N := by
            rw [tripotentPart_add_antitripotentPart]
  · rintro ⟨U, V, N, rfl, hUV, hVU, hUN, hNU, hVN, hNV, hU, hV, hN⟩
    have hN4 : N ^ (k + 4) = 0 := by rw [pow_add, hN, zero_mul]
    rw [ortho_sum_pow_three hUV hVU hUN hNU hVN hNV (n := k + 4) (by omega),
      ortho_sum_pow_three hUV hVU hUN hNU hVN hNV (n := k) hk,
      tripotent_pow_add_four hU hk, antitripotent_pow_add_four hV hk, hN4, hN]

end DrazinPeriodic4

section ConcreteMatrixWitness

open Matrix

abbrev Mat2R := Matrix (Fin 2) (Fin 2) ℝ
abbrev Idx6 := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)
abbrev Mat6R := Matrix Idx6 Idx6 ℝ

def K2 : Mat2R := !![0, 1; 1, 0]
def J2 : Mat2R := !![0, -1; 1, 0]
def N2 : Mat2R := !![0, 1; 0, 0]

theorem K2_sq : K2 ^ 2 = 1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K2, Matrix.mul_apply, Fin.sum_univ_two]

theorem J2_sq : J2 ^ 2 = -1 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two]

theorem N2_sq : N2 ^ 2 = 0 := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N2, Matrix.mul_apply, Fin.sum_univ_two]

theorem N2_ne_zero : N2 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Mat2R => M 0 1) h
  simp [N2] at h01

theorem K2_N2_noncomm : K2 * N2 ≠ N2 * K2 := by
  intro h
  have h00 := congrArg (fun M : Mat2R => M 0 0) h
  simp [K2, N2, Matrix.mul_apply, Fin.sum_univ_two] at h00

def blockDiag3 (A B C : Mat2R) : Mat6R :=
  Matrix.fromBlocks A 0 0 (Matrix.fromBlocks B 0 0 C)

theorem blockDiag3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Mat2R) :
    blockDiag3 A₁ B₁ C₁ * blockDiag3 A₂ B₂ C₂ =
      blockDiag3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  unfold blockDiag3
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem blockDiag3_pow (A B C : Mat2R) (n : ℕ) :
    blockDiag3 A B C ^ n = blockDiag3 (A ^ n) (B ^ n) (C ^ n) := by
  induction n with
  | zero =>
    simp [blockDiag3, Matrix.fromBlocks_one]
  | succ n ih =>
    rw [pow_succ, ih, blockDiag3_mul, ← pow_succ, ← pow_succ, ← pow_succ]

def T6 : Mat6R := blockDiag3 K2 J2 N2

theorem T6_pow6_eq_pow2 : T6 ^ 6 = T6 ^ 2 := by
  unfold T6
  rw [blockDiag3_pow, blockDiag3_pow]
  have hK6 : K2 ^ 6 = K2 ^ 2 := by
    calc K2 ^ 6 = (K2 ^ 2) ^ 3 := by noncomm_ring
      _ = 1 ^ 3 := by rw [K2_sq]
      _ = 1 := one_pow 3
      _ = K2 ^ 2 := K2_sq.symm
  have hJ6 : J2 ^ 6 = J2 ^ 2 := by
    calc J2 ^ 6 = (J2 ^ 2) ^ 3 := by noncomm_ring
      _ = (-1) ^ 3 := by rw [J2_sq]
      _ = -1 := by norm_num
      _ = J2 ^ 2 := J2_sq.symm
  have hN6 : N2 ^ 6 = N2 ^ 2 := by
    calc N2 ^ 6 = (N2 ^ 2) ^ 3 := by noncomm_ring
      _ = 0 ^ 3 := by rw [N2_sq]
      _ = 0 := by norm_num
      _ = N2 ^ 2 := N2_sq.symm
  rw [hK6, hJ6, hN6]

theorem T6_pow5_ne_T6 : T6 ^ 5 ≠ T6 := by
  intro h
  have hN : (T6 ^ 5) (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) =
      T6 (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 1)) := congrArg (fun M : Mat6R => M _ _) h
  have hN5 : N2 ^ 5 = 0 := by
    calc N2 ^ 5 = (N2 ^ 2) ^ 2 * N2 := by noncomm_ring
      _ = 0 ^ 2 * N2 := by rw [N2_sq]
      _ = 0 := by simp
  rw [T6, blockDiag3_pow] at hN
  change (N2 ^ 5) 0 1 = N2 0 1 at hN
  rw [hN5] at hN
  simp [N2] at hN

theorem T6_radPart_sq : radPart 2 T6 ^ 2 = 0 := by
  simpa using radPart_nilpotent (k := 2) T6_pow6_eq_pow2

end ConcreteMatrixWitness

end InfoGeometry.Algebraic.TripotentAntitripotentDrazin

#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.paraComplexPart4_sq
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.complexPart4_sq
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.complexPart4_mul_paraComplexPart4
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.tripotentPart_eq_paraComplexPart4_of_fourthRoot
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.antitripotentPart_eq_complexPart4_of_fourthRoot
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fourthRoot_drazinInverse
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fourthRoot_drazinProjection_eq_one
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fifthRootUnity_drazinInverse
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fivePotent_drazinProjection_eq
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fivePotent_right_radical_eq_zero
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.tripotentPart_cube
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.antitripotentPart_cube
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.antitripotentPart_mul_tripotentPart
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fivePotent_drazinInverse
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.radPart_nilpotent
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.drazinInvPeriodic_unique
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.drazinInvPeriodic_component_formula
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.radProj_eq_zero_iff_fourthRoot
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.fivePotent_iff_orthogonal_tripotent_antitripotent
#print axioms InfoGeometry.Algebraic.TripotentAntitripotentDrazin.periodic4_iff_tripotent_antitripotent_nilpotent
