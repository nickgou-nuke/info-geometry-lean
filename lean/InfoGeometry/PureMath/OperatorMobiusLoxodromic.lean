/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Complex Möbius Classification via `Tr²(γ)` (`PSL(2, ℂ)`)

Classifies elements of `PSL(2, ℂ)` by `tr_sq = (Tr γ)² ∈ ℂ` rather than the
naive `|Tr| < 2` criterion, which fails on purely imaginary traces such as
`Tr γ = i` (`|i| = 1 < 2`, yet `i² = -1` is strictly loxodromic).
-/

namespace InfoGeometry.PureMath.OperatorMobiusLoxodromic

/-- Exact classification of `PSL(2, ℂ)` elements via `tr_sq = (Tr γ)²`. -/
inductive MobiusClass (tr_sq : ℂ) where
  | parabolic  : tr_sq = 4 → MobiusClass tr_sq
  | elliptic   : tr_sq.im = 0 ∧ 0 ≤ tr_sq.re ∧ tr_sq.re < 4 → MobiusClass tr_sq
  | hyperbolic : tr_sq.im = 0 ∧ 4 < tr_sq.re → MobiusClass tr_sq
  | loxodromic : (tr_sq.im ≠ 0 ∨ tr_sq.re < 0) ∧ tr_sq ≠ 4 → MobiusClass tr_sq

/-- `Tr = i` has `Tr² = -1`, proving it is strictly loxodromic even though
    `|Tr| = 1 < 2`. -/
theorem tr_i_is_loxodromic :
    let tr : ℂ := Complex.I
    let tr_sq := tr ^ 2
    tr_sq = -1 ∧ tr_sq ≠ 4 ∧ (tr_sq.im ≠ 0 ∨ tr_sq.re < 0) := by
  dsimp
  refine ⟨Complex.I_sq, ?_, Or.inr ?_⟩
  · rw [Complex.I_sq]
    norm_num
  · rw [Complex.I_sq]
    norm_num

/-- Constructive loxodromic witness for `Tr = i`. -/
def tr_i_mobius_class : MobiusClass (Complex.I ^ 2) :=
  MobiusClass.loxodromic ⟨tr_i_is_loxodromic.2.2, tr_i_is_loxodromic.2.1⟩

end InfoGeometry.PureMath.OperatorMobiusLoxodromic
