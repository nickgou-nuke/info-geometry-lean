/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.UnifiedBridges

set_option autoImplicit false

/-! Kernel axiom audit for the algebraic compression claims in `UnifiedBridges`.
This checks declaration dependencies; it does not certify their physical
interpretations or supply analytic/semigroup structure. -/

#check InfoGeometry.Canonical.UnifiedBridges.compression_mul_iff_defect_zero
#check InfoGeometry.Canonical.UnifiedBridges.compression_mul_iff_bandlimited
#check InfoGeometry.Canonical.UnifiedBridges.incoming_channel_pow_zero
#check InfoGeometry.Canonical.UnifiedBridges.directed_compression_pow
#check InfoGeometry.Canonical.UnifiedBridges.directed_shift_separates_markovianity_and_dissipation
#check InfoGeometry.Canonical.UnifiedBridges.directed_compression_requires_no_return_channel

#print axioms InfoGeometry.Canonical.UnifiedBridges.compression_mul_iff_defect_zero
#print axioms InfoGeometry.Canonical.UnifiedBridges.compression_mul_iff_bandlimited
#print axioms InfoGeometry.Canonical.UnifiedBridges.incoming_channel_pow_zero
#print axioms InfoGeometry.Canonical.UnifiedBridges.directed_compression_pow
#print axioms InfoGeometry.Canonical.UnifiedBridges.directed_shift_separates_markovianity_and_dissipation
#print axioms InfoGeometry.Canonical.UnifiedBridges.directed_compression_requires_no_return_channel
