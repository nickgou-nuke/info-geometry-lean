/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A Rademacher-symbol obstruction to congruence descent

Source: Conrad--Burchards--Flammia, arXiv:2407.03270, Appendix E:
v1 equations (89)--(91), v3 equations (93)--(95).
The definitions below use the displayed rational sawtooth and finite
Dedekind sum, including both branches of the Dedekind symbol. The added
zero summand vanishes by `sawtooth_intCast`.

The two native integral special-linear matrices are congruent modulo five
but have symbols `1` and `-1`. Both have positive lower-left entry, trace
eight, and canonical reduced trace three. Consequently even the residue of
the symbol has no readout on the reduced matrix on this restricted domain.
This is a counterexample to the descent asserted in v1 equation (57), with
reduced trace interpreted by its canonical residue representative as below.

The modulo-five theorem quantifies over exact integer values of the rational
formula. It neither assumes global integrality nor attempts a ring map from
the rational numbers to `ZMod 5`.

This file proves a finite arithmetic obstruction. It does not construct
modular geodesics, a trefoil complement, or a linking-number identification.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.GKPRademacher

open scoped BigOperators MatrixGroups

/-- The rational sawtooth: zero at integers, fractional part minus one half
elsewhere. -/
def sawtooth (x : ℚ) : ℚ :=
  if x = (Int.floor x : ℚ) then 0 else x - (Int.floor x : ℚ) - 1 / 2

@[simp] theorem sawtooth_intCast (z : ℤ) : sawtooth (z : ℚ) = 0 := by
  simp [sawtooth]

/-- The exact finite Dedekind sum from Appendix E. The summation includes
zero, whose sawtooth factor is zero, and otherwise runs from `1` to `|c|-1`.
The signed denominator `c` is retained in both factors. -/
def dedekindSum (a c : ℤ) : ℚ :=
  ∑ k ∈ Finset.range c.natAbs,
    sawtooth ((k : ℚ) / (c : ℚ)) *
      sawtooth ((k : ℚ) * (a : ℚ) / (c : ℚ))

/-- The two-branch Dedekind symbol `Φ` in the paper. -/
def dedekindSymbol (A : SL(2, ℤ)) : ℚ :=
  if A 1 0 = 0 then (A 0 1 : ℚ) / (A 1 1 : ℚ)
  else ((A 0 0 + A 1 1 : ℤ) : ℚ) / (A 1 0 : ℚ) -
    12 * (Int.sign (A 1 0) : ℚ) * dedekindSum (A 0 0) (A 1 0)

/-- The Rademacher-symbol formula `ψ = Φ - 3 sign(c(a+d))`, with values
kept in `ℚ`; no separate integrality theorem is presumed. -/
def rademacherSymbol (A : SL(2, ℤ)) : ℚ :=
  dedekindSymbol A -
    3 * (Int.sign (A 1 0 * (A 0 0 + A 1 1)) : ℚ)

theorem rademacherSymbol_of_positive (A : SL(2, ℤ))
    (hc : 0 < A 1 0) (ht : 0 < A 0 0 + A 1 1) :
    rademacherSymbol A =
      ((A 0 0 + A 1 1 : ℤ) : ℚ) / (A 1 0 : ℚ) -
        12 * dedekindSum (A 0 0) (A 1 0) - 3 := by
  have hs := Int.sign_eq_one_of_pos hc
  have hst := Int.sign_eq_one_of_pos (mul_pos hc ht)
  simp [rademacherSymbol, dedekindSymbol, ne_of_gt hc, hs, hst]

theorem dedekindSum_three_two : dedekindSum 3 2 = 0 := by
  norm_num [dedekindSum, Finset.sum_range_succ, sawtooth]

theorem dedekindSum_three_seven : dedekindSum 3 7 = -(1 / 14 : ℚ) := by
  norm_num [dedekindSum, Finset.sum_range_succ, sawtooth]

/-- A positive hyperbolic integral lift. -/
def liftA : SL(2, ℤ) :=
  ⟨!![3, 7; 2, 5], by norm_num [Matrix.det_fin_two]⟩

/-- The transpose lift, with the same reduction modulo five. -/
def liftB : SL(2, ℤ) :=
  ⟨!![3, 2; 7, 5], by norm_num [Matrix.det_fin_two]⟩

theorem liftB_eq_transpose :
    (liftB : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.transpose (liftA : Matrix (Fin 2) (Fin 2) ℤ) := by decide

theorem lift_traces :
    Matrix.trace (liftA : Matrix (Fin 2) (Fin 2) ℤ) = 8 ∧
      Matrix.trace (liftB : Matrix (Fin 2) (Fin 2) ℤ) = 8 := by decide

theorem rademacher_liftA : rademacherSymbol liftA = 1 := by
  change ((8 : ℚ) / 2 - 12 * 1 * dedekindSum 3 2) - 3 * 1 = 1
  rw [dedekindSum_three_two]
  norm_num

theorem rademacher_liftB : rademacherSymbol liftB = -1 := by
  change ((8 : ℚ) / 7 - 12 * 1 * dedekindSum 3 7) - 3 * 1 = -1
  rw [dedekindSum_three_seven]
  norm_num

local notation "reduceFive" =>
  Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod 5))

theorem lifts_same_reduction : reduceFive liftA = reduceFive liftB := by decide

theorem reduced_trace_values :
    (Int.cast (Matrix.trace (liftA : Matrix (Fin 2) (Fin 2) ℤ)) : ZMod 5).val = 3 ∧
      (Int.cast (Matrix.trace (liftB : Matrix (Fin 2) (Fin 2) ℤ)) : ZMod 5).val = 3 := by decide

/-- A nonempty subdomain of the v1 descent claim. The trace of a residue is
interpreted using its canonical representative `ZMod.val`. Determinant one
is carried by the native special-linear type. -/
def PositiveHyperbolicModFive (A : SL(2, ℤ)) : Prop :=
  0 < A 1 0 ∧
    2 < Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ∧
      2 < (Int.cast (Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)) : ZMod 5).val

theorem liftA_admissible : PositiveHyperbolicModFive liftA := by
  unfold PositiveHyperbolicModFive
  decide

theorem liftB_admissible : PositiveHyperbolicModFive liftB := by
  unfold PositiveHyperbolicModFive
  decide

/-- Congruence of integral lifts does not determine the rational symbol. -/
theorem rademacher_not_factorsThrough :
    ¬ Function.FactorsThrough rademacherSymbol reduceFive := by
  intro h
  have heq := h lifts_same_reduction
  rw [rademacher_liftA, rademacher_liftB] at heq
  norm_num at heq

/-- Failure of readout persists after restricting to positive hyperbolic
lifts with canonical reduced trace strictly greater than two. -/
theorem no_rational_readout_on_positive_hyperbolic_domain :
    ¬ ∃ f : SL(2, ZMod 5) → ℚ,
      ∀ A : SL(2, ℤ), PositiveHyperbolicModFive A →
        f (reduceFive A) = rademacherSymbol A := by
  rintro ⟨f, hf⟩
  have ha := hf liftA liftA_admissible
  have hb := hf liftB liftB_admissible
  have heq : (1 : ℚ) = -1 := by
    calc
      (1 : ℚ) = rademacherSymbol liftA := rademacher_liftA.symm
      _ = f (reduceFive liftA) := ha.symm
      _ = f (reduceFive liftB) := congrArg f lifts_same_reduction
      _ = rademacherSymbol liftB := hb
      _ = -1 := rademacher_liftB
  norm_num at heq

/-- Even the residue of the symbol modulo five cannot be recovered from
the reduced matrix. Exact integer values are quantified explicitly, so the
statement requires neither a rational-to-finite-field cast nor a global
integrality theorem for `rademacherSymbol`. -/
theorem no_mod_five_readout_on_positive_hyperbolic_domain :
    ¬ ∃ f : SL(2, ZMod 5) → ZMod 5,
      ∀ A : SL(2, ℤ), PositiveHyperbolicModFive A →
        ∀ z : ℤ, rademacherSymbol A = (z : ℚ) →
          f (reduceFive A) = (z : ZMod 5) := by
  rintro ⟨f, hf⟩
  have ha : f (reduceFive liftA) = 1 := by
    simpa using hf liftA liftA_admissible 1 (by simpa using rademacher_liftA)
  have hb : f (reduceFive liftB) = -1 := by
    simpa using hf liftB liftB_admissible (-1) (by simpa using rademacher_liftB)
  have heq : (1 : ZMod 5) = -1 :=
    ha.symm.trans ((congrArg f lifts_same_reduction).trans hb)
  exact (by decide : (1 : ZMod 5) ≠ -1) heq

end InfoGeometry.Arithmetic.GKPRademacher
