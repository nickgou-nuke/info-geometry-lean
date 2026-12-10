/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Omega.GU.Window6AbelianizedParityChargeRootCartanSplitting
set_option autoImplicit false

/-!
Candidate repair for the bare numerical seed `boundary_parity_dim`.

This proves the dimension of the concrete three-bit parity vector space over
`F₂`.  It does not infer dimensions of Spin or Standard Model group centers.
-/

namespace Omega.Conclusion.Candidates

theorem boundary_parity_finrank :
    Module.finrank Omega.GU.Window6F2 Omega.GU.Window6BoundaryParityLattice = 3 := by
  simp [Omega.GU.Window6BoundaryParityLattice, Omega.GU.Window6BoundaryParityBlock,
    Omega.GU.Window6F2]

end Omega.Conclusion.Candidates
