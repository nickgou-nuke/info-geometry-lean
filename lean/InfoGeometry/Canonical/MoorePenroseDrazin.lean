/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.MoorePenrose
import InfoGeometry.Canonical.MoorePenroseDrazinCriterion
import InfoGeometry.Canonical.MoorePenroseDrazinObstruction
import Mathlib.Tactic.NoncommRing

/-!
# Moore–Penrose and Drazin Core–Nilpotent Splitting

Establishes the noncommutative core–nilpotent Fitting decomposition induced by
any Drazin inverse witness `IsDrazinInverse a d k` over an arbitrary associative
unital ring `R`:
- `drazinCore a d := a * (a * d)`
- `drazinNilp a d := a * (1 - a * d)`

Reuses `InfoGeometry.Canonical.Drazin` (`fittingRegularPart`,
`fittingNilpotentPart`), `InfoGeometry.Canonical.MoorePenrose`,
`InfoGeometry.Canonical.MoorePenroseDrazinCriterion`, and
`InfoGeometry.Canonical.MoorePenroseDrazinObstruction`.
-/

namespace InfoGeometry.Canonical.MoorePenroseDrazin

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.Drazin.IsDrazinInverse
open InfoGeometry.Canonical.MoorePenrose
open InfoGeometry.Canonical.MoorePenroseDrazinCriterion

section CoreNilpotent

variable {R : Type*} [Ring R]

/-- The Drazin core component `a * (a * d)` in an associative unital ring. -/
def drazinCore (a d : R) : R := a * (a * d)

/-- The Drazin nilpotent component `a * (1 - a * d)` in an associative unital ring. -/
def drazinNilp (a d : R) : R := a * (1 - a * d)

theorem drazinCore_eq_fittingRegularPart (a d : R) :
    drazinCore a d = fittingRegularPart a d := rfl

theorem drazinNilp_eq_fittingNilpotentPart (a d : R) :
    drazinNilp a d = fittingNilpotentPart a d := rfl

/-- Exact additive decomposition `drazinCore a d + drazinNilp a d = a`. -/
theorem drazinCore_add_drazinNilp (a d : R) :
    drazinCore a d + drazinNilp a d = a := by
  unfold drazinCore drazinNilp
  noncomm_ring

/-- Left-right orthogonality of the core and nilpotent components:
`drazinCore a d * drazinNilp a d = 0`. -/
theorem drazinCore_mul_drazinNilp_eq_zero {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    drazinCore a d * drazinNilp a d = 0 := by
  have hP : (a * d) * (a * d) = a * d :=
    projection_is_idempotent h
  have hcomm : a * (a * d) = (a * d) * a :=
    (projection_comm_self h).symm
  unfold drazinCore drazinNilp
  calc
    (a * (a * d)) * (a * (1 - a * d))
        = (a * ((a * d) * a)) * (1 - a * d) := by noncomm_ring
    _ = (a * (a * (a * d))) * (1 - a * d) := by rw [← hcomm]
    _ = (a * a) * ((a * d) * (1 - a * d)) := by noncomm_ring
    _ = (a * a) * (a * d - (a * d) * (a * d)) := by noncomm_ring
    _ = (a * a) * 0 := by rw [hP, sub_self]
    _ = 0 := by rw [mul_zero]

/-- Right-left orthogonality of the nilpotent and core components:
`drazinNilp a d * drazinCore a d = 0`. -/
theorem drazinNilp_mul_drazinCore_eq_zero {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    drazinNilp a d * drazinCore a d = 0 := by
  have hP : (a * d) * (a * d) = a * d :=
    projection_is_idempotent h
  have hcomm : a * (a * d) = (a * d) * a :=
    (projection_comm_self h).symm
  unfold drazinCore drazinNilp
  calc
    (a * (1 - a * d)) * (a * (a * d))
        = a * ((1 - a * d) * (a * (a * d))) := by noncomm_ring
    _ = a * ((1 - a * d) * ((a * d) * a)) := by rw [hcomm]
    _ = a * (((1 - a * d) * (a * d)) * a) := by noncomm_ring
    _ = a * ((a * d - (a * d) * (a * d)) * a) := by noncomm_ring
    _ = a * (0 * a) := by rw [hP, sub_self]
    _ = 0 := by simp

/-- The nilpotent part vanishes at power `k + 1`: `(drazinNilp a d) ^ (k + 1) = 0`. -/
theorem drazinNilp_pow_succ_eq_zero {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    (drazinNilp a d) ^ (k + 1) = 0 :=
  fittingNilpotentPart_pow_succ_eq_zero h

/-- Kato–Bruhat singularity annihilation: `d * drazinNilp a d = 0`. -/
theorem drazinInverse_mul_drazinNilp_eq_zero {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    d * drazinNilp a d = 0 := by
  have hP : (a * d) * (a * d) = a * d :=
    projection_is_idempotent h
  unfold drazinNilp
  calc
    d * (a * (1 - a * d)) = (d * a) * (1 - a * d) := by noncomm_ring
    _ = (a * d) * (1 - a * d) := by rw [← h.comm]
    _ = a * d - (a * d) * (a * d) := by noncomm_ring
    _ = 0 := by rw [hP, sub_self]

/-- Symmetric annihilation from the right: `drazinNilp a d * d = 0`. -/
theorem drazinNilp_mul_drazinInverse_eq_zero {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    drazinNilp a d * d = 0 := by
  have hcomm : a * d = d * a := h.comm
  unfold drazinNilp
  calc
    (a * (1 - a * d)) * d = a * d - a * (a * d * d) := by noncomm_ring
    _ = a * d - a * ((d * a) * d) := by rw [hcomm]
    _ = a * d - a * d := by rw [h.idempotent]
    _ = 0 := sub_self (a * d)

/-- The Drazin core component `drazinCore a d` has `d` as an index-1 (group) inverse. -/
theorem drazinCore_isDrazinInverse_one {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) :
    IsDrazinInverse (drazinCore a d) d 1 := by
  have hcomm : a * d = d * a := h.comm
  have hid : d * a * d = d := h.idempotent
  have hP : (a * d) * (a * d) = a * d := projection_is_idempotent h
  have hud : drazinCore a d * d = a * d := by
    unfold drazinCore
    calc
      a * (a * d) * d = a * ((a * d) * d) := by noncomm_ring
      _ = a * ((d * a) * d) := by rw [hcomm]
      _ = a * d := by rw [hid]
  have hdu : d * drazinCore a d = a * d := by
    unfold drazinCore
    calc
      d * (a * (a * d)) = (d * a) * (a * d) := by noncomm_ring
      _ = (a * d) * (a * d) := by rw [← hcomm]
      _ = a * d := hP
  refine IsDrazinInverse.mk (hud.trans hdu.symm) ?_ ?_
  · rw [hdu]
    calc
      (a * d) * d = (d * a) * d := by rw [hcomm]
      _ = d := hid
  · rw [pow_two, pow_one, mul_assoc, hud]
    unfold drazinCore
    calc
      a * (a * d) * (a * d) = a * ((a * d) * (a * d)) := by noncomm_ring
      _ = a * (a * d) := by rw [hP]

end CoreNilpotent

section MoorePenroseBridge

variable {R : Type*} [Ring R] [StarRing R]

/-- A commuting Moore–Penrose inverse yields trivial nilpotent component
(`drazinNilp a b = 0`) and `drazinCore a b = a`. -/
theorem drazinNilp_eq_zero_of_moorePenrose_comm {a b : R}
    (hMP : IsMoorePenroseInverse a b) (hcomm : Commute a b) :
    drazinNilp a b = 0 ∧ drazinCore a b = a := by
  have hnil : drazinNilp a b = 0 := by
    unfold drazinNilp
    calc
      a * (1 - a * b) = a - a * (a * b) := by noncomm_ring
      _ = a - a * (b * a) := by rw [hcomm.eq]
      _ = a - a * b * a := by noncomm_ring
      _ = 0 := by rw [hMP.aba_eq_a, sub_self]
  have hcore : drazinCore a b = a := by
    have hsum := drazinCore_add_drazinNilp a b
    rw [hnil, add_zero] at hsum
    exact hsum
  exact ⟨hnil, hcore⟩

/-- Over a star ring, if `a` is self-adjoint and `d` is its Drazin inverse,
then the Drazin core `drazinCore a d` is self-adjoint. -/
theorem drazinCore_star_of_selfAdjoint {a d : R} {k : ℕ}
    (h : IsDrazinInverse a d k) (ha : star a = a) :
    star (drazinCore a d) = drazinCore a d := by
  have hd : star d = d := star_eq_self_of_selfAdjoint h ha
  have hcomm_proj : a * (a * d) = (a * d) * a := (projection_comm_self h).symm
  unfold drazinCore
  calc
    star (a * (a * d)) = star (a * d) * star a := by rw [star_mul]
    _ = (star d * star a) * star a := by rw [star_mul]
    _ = (d * a) * a := by simp [ha, hd]
    _ = (a * d) * a := by rw [← h.comm]
    _ = a * (a * d) := hcomm_proj.symm

end MoorePenroseBridge

end InfoGeometry.Canonical.MoorePenroseDrazin
