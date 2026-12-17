/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Statements.ChiralKreinIsotropyStatement
import InfoGeometry.OperatorAlgebra.ChiralKreinIsotropyObstruction

/-!
# Verified Bridge: Chiral Krein Isotropy & `Cl(1,1)` Pseudoscalar Chirality
-/

namespace InfoGeometry.Statements

open InfoGeometry.OperatorAlgebra.ChiralKreinIsotropyObstruction

theorem chiral_krein_isotropy_proved : ChiralKreinIsotropyClaim := by
  refine ⟨?_, ?_⟩
  · simpa [weylGamma0, weylPL, kreinAdj] using weyl_chiral_left_isotropic
  · intro A _ x y hx hy hanti
    exact cl11_chirality_sq x y hx hy hanti

end InfoGeometry.Statements
