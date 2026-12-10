/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.NCG.KMSGNSCore
set_option autoImplicit false

/-!
# Kernel axiom audit for the noncommutative KMS/GNS core

The declarations below are algebraic identities on the carriers stated in the
owner. In particular, the pairing identities do not assert positivity or a
completed GNS Hilbert space.
-/

#print axioms InfoGeometry.NCG.Core.KMSState.state_modular_invariance
#print axioms InfoGeometry.NCG.Core.KMSState.centralizer_comm
#print axioms InfoGeometry.NCG.Core.gnsInner_left_regular
#print axioms InfoGeometry.NCG.Core.gnsInner_isometry
#print axioms InfoGeometry.NCG.Core.connesPerturb_normalized
