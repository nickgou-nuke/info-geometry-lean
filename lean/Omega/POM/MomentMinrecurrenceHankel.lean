/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import Omega.Folding.MomentRecurrence

/-!
# Second collision-moment recurrence

The repository proves a three-step recurrence for its actual second fiber
moment. This module exposes that result over `ℚ`. It does not claim minimal
recurrence order or a finite-state representation, and it does not generalize
the recurrence to all moment orders.
-/

namespace Omega.POM

/-- The second fiber-multiplicity moment, viewed as a rational sequence. -/
noncomputable def pomSecondMomentSequence (m : ℕ) : ℚ :=
  (Omega.momentSum 2 m : ℚ)

/-- The proved three-step recurrence for the actual second moment sequence. -/
theorem pom_second_moment_recurrence (m : ℕ) :
    pomSecondMomentSequence (m + 3) + 2 * pomSecondMomentSequence m =
      2 * pomSecondMomentSequence (m + 2) +
        2 * pomSecondMomentSequence (m + 1) := by
  unfold pomSecondMomentSequence
  exact_mod_cast Omega.momentSum_two_recurrence m

end Omega.POM

#print axioms Omega.POM.pom_second_moment_recurrence
