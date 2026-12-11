/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimonSuperalgebra

set_option autoImplicit false

/-! Kernel axiom audit for the finite parity, supertrace, and radical-weighted
operator claims. The radical operator is not asserted to be Bost–Connes data. -/

#check PrimonSuperalgebra.vonMangoldt_supertrace_eq_sum_moebius_log
#check PrimonSuperalgebra.neg_supertrace_fermionEnergy_eq_native_vonMangoldt
#check PrimonSuperalgebra.primonH_radical_eq_primonH_iff
#check PrimonSuperalgebra.primonH_radical_ne_primonH_at_four
#check PrimonSuperalgebra.primonH_radical_eq_primonH_at_zero_but_not_squarefree

#print axioms PrimonSuperalgebra.vonMangoldt_supertrace_eq_sum_moebius_log
#print axioms PrimonSuperalgebra.neg_supertrace_fermionEnergy_eq_native_vonMangoldt
#print axioms PrimonSuperalgebra.primonH_radical_eq_primonH_iff
#print axioms PrimonSuperalgebra.primonH_radical_ne_primonH_at_four
#print axioms PrimonSuperalgebra.primonH_radical_eq_primonH_at_zero_but_not_squarefree
