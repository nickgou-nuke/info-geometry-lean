/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Omega.SPG.HypercubeGradientConsistency

set_option autoImplicit false

namespace Omega.Conclusion

open Omega.SPG

/-- Four real numbers whose sum saturates the triangle-inequality bound have
the same sign and magnitude.  This is the equality case needed for rigidity
of the uniform residual minimizer on a four-cycle. -/
theorem four_term_abs_bound_eq {a b c d s : ℚ}
    (hsum : a + b + c + d = s)
    (ha : |a| ≤ |s| / 4) (hb : |b| ≤ |s| / 4)
    (hc : |c| ≤ |s| / 4) (hd : |d| ≤ |s| / 4) :
    a = s / 4 ∧ b = s / 4 ∧ c = s / 4 ∧ d = s / 4 := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at ha hb hc hd
    rcases abs_le.mp ha with ⟨_, ha⟩
    rcases abs_le.mp hb with ⟨_, hb⟩
    rcases abs_le.mp hc with ⟨_, hc⟩
    rcases abs_le.mp hd with ⟨_, hd⟩
    constructor
    · linarith [hsum, hb, hc, hd]
    constructor
    · linarith [hsum, ha, hc, hd]
    constructor
    · linarith [hsum, ha, hb, hd]
    · linarith [hsum, ha, hb, hc]
  · have hs' : s ≤ 0 := hs
    rw [abs_of_nonpos hs'] at ha hb hc hd
    rcases abs_le.mp ha with ⟨ha, _⟩
    rcases abs_le.mp hb with ⟨hb, _⟩
    rcases abs_le.mp hc with ⟨hc, _⟩
    rcases abs_le.mp hd with ⟨hd, _⟩
    constructor
    · linarith [hsum, hb, hc, hd]
    constructor
    · linarith [hsum, ha, hc, hd]
    constructor
    · linarith [hsum, ha, hb, hd]
    · linarith [hsum, ha, hb, hc]

/-- If a square-cycle potential attains the optimal uniform bound
`|circulation| / 4`, then every edge residual is forced to equal the signed
average `circulation / 4`.  Thus the minimizer is rigid at the level of its
residual cochain, even though the potential itself is defined only up to an
additive constant. -/
theorem square_cycle_optimal_residual_rigidity (ω f : Fin 4 → ℚ)
    (hbound : ∀ i, |squareResidual ω f i| ≤ |squareCirculation ω| / 4) :
    ∀ i, squareResidual ω f i = squareCirculation ω / 4 := by
  have hsum : (∑ i : Fin 4, squareResidual ω f i) = squareCirculation ω :=
    square_residual_sum_eq_circulation ω f
  have hfour : squareResidual ω f 0 + squareResidual ω f 1 +
      squareResidual ω f 2 + squareResidual ω f 3 = squareCirculation ω := by
    simpa [Fin.sum_univ_succ, add_assoc] using hsum
  have heq := four_term_abs_bound_eq hfour (hbound 0) (hbound 1)
    (hbound 2) (hbound 3)
  intro i
  fin_cases i
  · exact heq.1
  · exact heq.2.1
  · exact heq.2.2.1
  · exact heq.2.2.2

end Omega.Conclusion
