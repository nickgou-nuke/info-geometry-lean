/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Routing.BirkhoffVonNeumann
set_option autoImplicit false

/-! Kernel axiom audit for the invariant vector theorem of the Birkhoff polytope. -/

#print axioms BirkhoffRouting.IsDoublyStochastic
#print axioms BirkhoffRouting.BirkhoffPolytope
#print axioms BirkhoffRouting.IsPermutationMatrix
#print axioms BirkhoffRouting.perm_matrix_is_doubly_stochastic
#print axioms BirkhoffRouting.birkhoff_polytope_convex
#print axioms BirkhoffRouting.permMatrixCone
#print axioms BirkhoffRouting.permMatrix_mem_permMatrixCone
#print axioms BirkhoffRouting.doublyStochastic_mem_permMatrixCone
#print axioms BirkhoffRouting.birkhoff_von_neumann_decomposition
#print axioms BirkhoffRouting.sinkhorn_step_row_sum_one
#print axioms BirkhoffRouting.sinkhorn_step_col_sum_one
#print axioms BirkhoffRouting.doubly_stochastic_is_contraction
