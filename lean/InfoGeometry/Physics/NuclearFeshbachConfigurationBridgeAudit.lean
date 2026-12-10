/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachConfigurationBridge

set_option autoImplicit false

/-! Axiom audit for the concrete JUN45/QPNM Feshbach configuration bridge. -/

#print axioms InfoGeometry.Physics.NuclearFeshbachConfigurationBridge.modelMatrix_add
#print axioms InfoGeometry.Physics.NuclearFeshbachConfigurationBridge.modelMatrix_projection_sandwich
#print axioms InfoGeometry.Physics.NuclearFeshbachConfigurationBridge.effectiveHamiltonian_on_model
#print axioms InfoGeometry.Physics.NuclearFeshbachConfigurationBridge.effective_modelMatrix
#print axioms InfoGeometry.Physics.NuclearFeshbachConfigurationBridge.full_eigen_equation_iff_corrected_matrix
