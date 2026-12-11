/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Authors
-/
import Mathlib
import InfoGeometry.Canonical.ZornNavierStokesHydrodynamicBridge

set_option autoImplicit false

open InfoGeometry.Canonical.ZornNavierStokesHydrodynamic

#print axioms solenoidalVelocity_is_divergence_free
#print axioms magneticReadout_eq_solenoidalVelocity
#print axioms magneticReadout_is_divergence_free
#print axioms zorn_pure_vector_square_noncomm
#print axioms zorn_pure_vector_square
#print axioms zorn_symmetrized_vector_product
#print axioms zorn_pure_vector_trace_kinetic
#print axioms real_two_by_two_matrix_has_noncommuting_pair
#print axioms stressBoundaryPoly_expand
#print axioms square_difference_identity
#print axioms jordanStressMatrix_det
#print axioms jordanStressMatrix_trace
#print axioms jordanStressMatrix_trace_pos
#print axioms normalized_factorization
#print axioms J_g_det
#print axioms J_g_trace
#print axioms J_g_mul_inv
#print axioms J_g_inv_mul
#print axioms planeCovering_left_inv
#print axioms planeCovering_right_inv
#print axioms J_g_charpoly_eq
#print axioms eigenvalue_product_eq_det
#print axioms eigenvalue_root_pos
#print axioms eigenvalue_root_neg
