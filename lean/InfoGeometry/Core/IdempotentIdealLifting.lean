/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.NewtonIdempotentCorrection
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Idempotents
set_option autoImplicit false

/-!
# Polynomial idempotent lifting through two-sided ideals

The polynomial and its finite termination are owned by
`Core.IdempotentDefectIteration`. This file proves the ideal-power estimates
and congruence preservation needed to lift quotient idempotents. Every
polynomial calculation is over an arbitrary associative unital ring.

`Nat.clog 2 m` is the explicit sufficient iteration count for a defect
annihilated by the `m`th power. Lifting a complete orthogonal family uses
Mathlib's simultaneous lifting theorem, not independent polynomial correction.
-/

namespace InfoGeometry.Core.IdempotentGraphGrassmannian

variable {R : Type*} [Ring R]

/-- Each correction changes the seed by a left multiple of its defect. -/
theorem newtonPeirceStep_sub_self (x : R) :
    newtonPeirceStep x - x = (1 - 2 * x) * idempotencyDefect x := by
  unfold newtonPeirceStep idempotencyDefect
  noncomm_ring

/-- The left-factor version of the existing quadratic defect identity. -/
theorem idempotencyDefect_newtonPeirceStep_left (x : R) :
    idempotencyDefect (newtonPeirceStep x) =
      ((2 * x - 1) ^ 2 - 4) * idempotencyDefect x ^ 2 := by
  simp only [idempotencyDefect, newtonPeirceStep, pow_two]
  noncomm_ring

/-- The defect after `n` corrections lies in the `2^n`th ideal power. -/
theorem newtonPeirceStep_iterates_defect_mem_pow
    (K : Ideal R) [K.IsTwoSided] {x : R}
    (hx : idempotencyDefect x ∈ K) (n : ℕ) :
    idempotencyDefect (newtonPeirceStep^[n] x) ∈ K ^ (2 ^ n) := by
  obtain ⟨q, _, hq⟩ := idempotencyDefect_newtonPeirceStep_iterate_factor x n
  rw [hq]
  exact (K ^ (2 ^ n)).mul_mem_right q (Ideal.pow_mem_pow hx _)

/-- Consecutive iterates agree to the same dyadic ideal precision. -/
theorem newtonPeirceStep_iterates_succ_sub_mem_pow
    (K : Ideal R) [K.IsTwoSided] {x : R}
    (hx : idempotencyDefect x ∈ K) (n : ℕ) :
    newtonPeirceStep^[n + 1] x - newtonPeirceStep^[n] x ∈ K ^ (2 ^ n) := by
  rw [Function.iterate_succ_apply', newtonPeirceStep_sub_self]
  exact (K ^ (2 ^ n)).mul_mem_left _
    (newtonPeirceStep_iterates_defect_mem_pow K hx n)

/-- Every polynomial correction remains in the original coset. -/
theorem newtonPeirceStep_iterates_sub_mem
    (K : Ideal R) [K.IsTwoSided] {x : R}
    (hx : idempotencyDefect x ∈ K) (n : ℕ) :
    newtonPeirceStep^[n] x - x ∈ K := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep : newtonPeirceStep^[n + 1] x - newtonPeirceStep^[n] x ∈ K :=
        Ideal.pow_le_self (by positivity)
          (newtonPeirceStep_iterates_succ_sub_mem_pow K hx n)
      simpa only [sub_add_sub_cancel] using K.add_mem hstep ih

/-- A quotient idempotent is exactly an ambient element with ideal-valued defect. -/
theorem quotient_isIdempotentElem_iff (K : Ideal R) [K.IsTwoSided] (x : R) :
    IsIdempotentElem (Ideal.Quotient.mk K x) ↔ idempotencyDefect x ∈ K := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  simp only [idempotencyDefect, map_sub, map_mul, sub_eq_zero, IsIdempotentElem]

/-- Nilpotence of the ideal supplies the existing elementwise termination
certificate. The corrected element is computed from the specified seed. -/
theorem newtonPeirceStep_iterates_lift_of_ideal_pow_eq_bot
    (K : Ideal R) [K.IsTwoSided] {x : R} {m n : ℕ}
    (hx : idempotencyDefect x ∈ K) (hK : K ^ m = ⊥) (hmn : m ≤ 2 ^ n) :
    IsIdempotentElem (newtonPeirceStep^[n] x) ∧
      newtonPeirceStep^[n] x - x ∈ K := by
  have hnil : idempotencyDefect x ^ m = 0 := by
    have hmem := Ideal.pow_mem_pow hx m
    rw [hK, Submodule.mem_bot] at hmem
    exact hmem
  exact ⟨newtonPeirceStep_iterate_idempotent_of_defect_pow_zero hnil hmn,
    newtonPeirceStep_iterates_sub_mem K hx n⟩

/-- The natural-number ceiling logarithm gives a concrete sufficient depth. -/
theorem newtonPeirceStep_clog_lift_of_ideal_pow_eq_bot
    (K : Ideal R) [K.IsTwoSided] {x : R} {m : ℕ}
    (hx : idempotencyDefect x ∈ K) (hK : K ^ m = ⊥) :
    IsIdempotentElem (newtonPeirceStep^[Nat.clog 2 m] x) ∧
      newtonPeirceStep^[Nat.clog 2 m] x - x ∈ K :=
  newtonPeirceStep_iterates_lift_of_ideal_pow_eq_bot K hx hK
    (Nat.le_pow_clog (by decide) m)

/-- A nilpotent two-sided ideal has a nil quotient kernel. -/
theorem quotient_ker_isNilpotent_of_ideal_pow_eq_bot
    (K : Ideal R) [K.IsTwoSided] {m : ℕ} (hK : K ^ m = ⊥) :
    ∀ x ∈ RingHom.ker (Ideal.Quotient.mk K), IsNilpotent x := by
  intro x hx
  have hxK : x ∈ K := by simpa using hx
  refine ⟨m, ?_⟩
  have hmem := Ideal.pow_mem_pow hxK m
  simpa only [hK, Submodule.mem_bot] using hmem

/-- Complete finite orthogonal frames lift simultaneously through a nilpotent
ideal. Mathlib supplies the corner induction that preserves orthogonality. -/
theorem completeOrthogonalIdempotents_lift_of_ideal_pow_eq_bot
    (K : Ideal R) [K.IsTwoSided] {m : ℕ} (hK : K ^ m = ⊥)
    {ι : Type*} [Fintype ι] {e : ι → R ⧸ K}
    (he : CompleteOrthogonalIdempotents e) :
    ∃ e' : ι → R, CompleteOrthogonalIdempotents e' ∧
      Ideal.Quotient.mk K ∘ e' = e := by
  apply CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker
    (Ideal.Quotient.mk K) (quotient_ker_isNilpotent_of_ideal_pow_eq_bot K hK) he
  intro i
  exact Ideal.Quotient.mk_surjective (e i)

end InfoGeometry.Core.IdempotentGraphGrassmannian
