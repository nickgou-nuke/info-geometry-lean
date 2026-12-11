/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ModularSurprisalP0Horizon

set_option autoImplicit false

/-!
# Axiom audit for the modular surprisal operator and the `P₀` horizon
-/

namespace InfoGeometry.Canonical.ModularSurprisalP0HorizonAudit

open InfoGeometry.Canonical.ModularSurprisalP0Horizon

#print axioms exp_neg_modularSurprisal
#print axioms modularSurprisal_unique
#print axioms modularSurprisal_gibbs
#print axioms modular_kms
#print axioms modularFlow_fixes_state
#print axioms bw_modularSurprisal
#print axioms bw_modularSurprisal_mul_P0
#print axioms bw_horizon_iff
#print axioms bwState_trace
#print axioms bwState_horizon_compression
#print axioms bwState_horizon_readout
#print axioms J3_antisymmetric
#print axioms J3_sq
#print axioms bw_J3_commute
#print axioms bwState_mul_J3
#print axioms J3_mul_bwState
#print axioms bwState_J3_readout
#print axioms stage_noncommutative

end InfoGeometry.Canonical.ModularSurprisalP0HorizonAudit
