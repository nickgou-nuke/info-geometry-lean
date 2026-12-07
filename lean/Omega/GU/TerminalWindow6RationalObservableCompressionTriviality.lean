/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/- SPDX-License-Identifier: Apache-2.0 -/

import Omega.GU.CongruenceM6IdempotentsFourRegistered
import Omega.GU.Window6LowrankNeedsObservableCompression

set_option autoImplicit false

namespace Omega.GU

open Submodule

/-- The finite arithmetic classification and the conditional observable-envelope conclusion.
The carrier, bracket, generators, and closure hypotheses are explicit theorem parameters. -/
theorem paper_terminal_window6_rational_observable_compression_triviality
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (bracket : V → V → V) (generators ambient : Submodule ℚ V)
    (generators_le_ambient : generators ≤ ambient)
    (ambient_bracketClosed : BracketClosed bracket ambient)
    (lieClosure_top : ∀ lieClosure : Submodule ℚ V,
      generators ≤ lieClosure → BracketClosed bracket lieClosure →
        (∀ W : Submodule ℚ V,
          generators ≤ W → BracketClosed bracket W → lieClosure ≤ W) →
            lieClosure = ⊤) :
    Omega.GU.CongruenceM6IdempotentsFour.idem21.card = 4 ∧
      nontrivialIdempotentsZMod21 = ({7, 15} : Finset (ZMod 21)) ∧ ambient = ⊤ := by
  refine ⟨Omega.GU.CongruenceM6IdempotentsFour.paper_congruence_m6_idempotents_four.1,
    nontrivialIdempotentsZMod21_eq_seven_and_fifteen, ?_⟩
  exact paper_window6_lowrank_needs_observable_compression bracket generators ambient
    generators_le_ambient ambient_bracketClosed lieClosure_top

end Omega.GU
