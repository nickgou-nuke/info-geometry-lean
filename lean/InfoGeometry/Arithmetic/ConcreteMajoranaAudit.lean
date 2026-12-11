/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Arithmetic.ConcreteMajorana

set_option autoImplicit false

/-!
# Axiom audit for the concrete Majorana matrix bridge

These kernel queries record the axiom dependencies of the concrete Peirce
specialization and its noncommutative orientation results.
-/

namespace InfoGeometry.Arithmetic.ConcreteMajorana

#print axioms BK_Matrix
#print axioms Rho_Matrix
#print axioms CombinedDirac_Matrix
#print axioms bk_sq_is_id
#print axioms rho_sq_is_id
#print axioms rho_anticommutes_bk
#print axioms combined_dirac_sq
#print axioms combined_dirac_formula
#print axioms trivial_majorana_dirac_square
#print axioms modeEnergyCoefficient_zero

end InfoGeometry.Arithmetic.ConcreteMajorana
