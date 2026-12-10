/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Omega.SPG.HypercubeGradientConsistency

set_option autoImplicit false

namespace Omega.SPG

/-- On the oriented four-cycle, equal residual cochains arise exactly from
potentials differing by an additive constant. This identifies the full gauge
freedom of the concrete finite square model. -/
theorem square_residual_eq_iff_potential_diff_constant (ω f g : Fin 4 → ℚ) :
    (∀ i, squareResidual ω f i = squareResidual ω g i) ↔
      ∃ c : ℚ, ∀ v, g v = f v + c := by
  constructor
  · intro h
    have hstep : ∀ i, g (squareNext i) - f (squareNext i) = g i - f i := by
      intro i
      have hi := h i
      dsimp [squareResidual] at hi
      linarith
    have h01 : g 1 - f 1 = g 0 - f 0 := by
      simpa [squareNext] using hstep 0
    have h12 : g 2 - f 2 = g 1 - f 1 := by
      simpa [squareNext] using hstep 1
    have h23 : g 3 - f 3 = g 2 - f 2 := by
      simpa [squareNext] using hstep 2
    refine ⟨g 0 - f 0, ?_⟩
    intro v
    fin_cases v <;> simp_all <;> linarith
  · rintro ⟨c, hc⟩ i
    have hi := hc i
    have hn := hc (squareNext i)
    rw [squareResidual, squareResidual, hn, hi]
    ring

end Omega.SPG
