/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/- SPDX-License-Identifier: Apache-2.0 -/

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace Omega.GU.CongruenceM6IdempotentsFour

/-- The idempotents in `ZMod 21`. -/
def idem21 : Finset (ZMod 21) := Finset.univ.filter (fun x => x * x = x)

set_option maxHeartbeats 400000 in
/-- The four idempotents in `ZMod 21` are exactly `0`, `1`, `7`, and `15`.
The cardinality statement used by downstream arithmetic arguments is included
as the first component. -/
theorem paper_congruence_m6_idempotents_four :
    idem21.card = 4 ∧ idem21 = ({0, 1, 7, 15} : Finset (ZMod 21)) := by
  decide

end Omega.GU.CongruenceM6IdempotentsFour
