/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.ModularDoubledRealHopfFibration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
set_option autoImplicit false

/-!
Counterexample to the removed `modularAutomorphism_preserves_fiber` label.

`ModularAutomorphismGroup` contains no projection or fiber data.  The theorem
below gives a concrete group satisfying all of its fields whose action does
not preserve fibers of the first-coordinate projection on `ℝ × ℝ`.
-/

namespace InfoGeometry.Categorical.Candidates

open InfoGeometry.Categorical.ModularDoubledRealHopfFibration
open InfoGeometry.Categorical.ModularDoubledRealHopfFibration.ModularDoubledRealHopf

noncomputable def hyperbolicMixing (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh t * x.1 + Real.sinh t * x.2,
   Real.sinh t * x.1 + Real.cosh t * x.2)

noncomputable def hyperbolicMixingGroup : ModularAutomorphismGroup ℝ where
  σ := hyperbolicMixing
  σ_zero := by
    intro x
    rcases x with ⟨a, b⟩
    ext <;> simp [hyperbolicMixing]
  σ_add := by
    intro s t x
    rcases x with ⟨a, b⟩
    ext <;> simp only [hyperbolicMixing, Real.cosh_add, Real.sinh_add] <;> ring
  σ_twist_comm := by
    intro t x
    rcases x with ⟨a, b⟩
    ext <;> simp only [doubledSwap, hyperbolicMixing] <;> ring

/-- Commutation with the swap does not force preservation of fibers of
`Prod.fst`: two points in the same fiber acquire different first coordinates
under the time-one hyperbolic mixing action. -/
theorem modular_automorphism_fields_do_not_force_fst_fiber_preservation :
    ∃ (G : ModularAutomorphismGroup ℝ) (t : ℝ) (x y : ℝ × ℝ),
      x.1 = y.1 ∧ (G.σ t x).1 ≠ (G.σ t y).1 := by
  have hsinh : 0 < Real.sinh (1 : ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨hyperbolicMixingGroup, 1, (0, 0), (0, 1), rfl, ?_⟩
  norm_num [hyperbolicMixingGroup, hyperbolicMixing]
  exact (ne_of_gt hsinh).symm

end InfoGeometry.Categorical.Candidates
