/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/- SPDX-License-Identifier: Apache-2.0 -/

import Omega.GU.CongruenceM6IdempotentsFour

set_option autoImplicit false

namespace Omega.GU

def nontrivialIdempotentsZMod21 : Finset (ZMod 21) :=
  Finset.univ.filter (fun e => e * e = e ∧ e ≠ 0 ∧ e ≠ 1)

/-- Exact classification of nontrivial idempotents modulo 21, complementing
the full four-element classification in the arithmetic owner. -/
theorem nontrivialIdempotentsZMod21_eq_seven_and_fifteen :
    nontrivialIdempotentsZMod21 = ({7, 15} : Finset (ZMod 21)) := by
  decide

end Omega.GU
