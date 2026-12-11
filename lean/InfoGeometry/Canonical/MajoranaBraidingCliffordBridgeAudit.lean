/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.MajoranaBraidingCliffordBridge

set_option autoImplicit false

#print axioms MajoranaBraidingCliffordBridge.mat2Diag_mul
#print axioms MajoranaBraidingCliffordBridge.braid_diagonal_plus_pow4
#print axioms MajoranaBraidingCliffordBridge.braid_diagonal_minus_pow4
#print axioms MajoranaBraidingCliffordBridge.majorana_product_sq_eq
#print axioms MajoranaBraidingCliffordBridge.majorana_braid_r12_pow4_eq
#print axioms MajoranaBraidingCliffordBridge.majorana_braid_r12_pow8_eq

/- The imported owner currently formalizes the diagonal two-mode braid and its
fourth/eighth powers. It does not formalize the additional multi-generator
commutator, unitarity, braid-relation, or conjugation claims; those are not
included here as proved axiom-audit targets. -/
