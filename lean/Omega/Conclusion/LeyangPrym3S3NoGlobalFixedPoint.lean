/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic

namespace Omega.Conclusion

/-!
This file proves a finite group-action fact relevant to an S₃-action on three kernel points. It does
not construct a number field, a Galois representation, or a correspondence between rational points
and fixed points.
-/

/-- The standard three-cycle in the permutation group on three letters. -/
def leyangPrym3S3ThreeCycle : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 1 * Equiv.swap 1 2

/-- The standard three-cycle fixes none of the three letters. -/
theorem leyangPrym3S3ThreeCycle_no_fixed_points (i : Fin 3) :
    leyangPrym3S3ThreeCycle i ≠ i := by
  fin_cases i <;> decide

/-- A group whose permutation representation surjects onto `S₃` has no globally fixed letter. -/
theorem leyangPrym3S3_surjective_action_has_no_global_fixed_point
    {G : Type*} [Group G] (ρ : G →* Equiv.Perm (Fin 3))
    (hρ : Function.Surjective ρ) : ¬ ∃ i : Fin 3, ∀ g : G, ρ g i = i := by
  rintro ⟨i, hfixed⟩
  obtain ⟨g, hg⟩ := hρ leyangPrym3S3ThreeCycle
  have h := hfixed g
  rw [hg] at h
  exact leyangPrym3S3ThreeCycle_no_fixed_points i h

end Omega.Conclusion
