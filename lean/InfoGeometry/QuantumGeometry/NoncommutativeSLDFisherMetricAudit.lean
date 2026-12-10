/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.QuantumGeometry.NoncommutativeSLDFisherMetric
set_option autoImplicit false

/-! # Kernel audit for the canonical SLD operator geometry. -/

namespace InfoGeometry.QuantumGeometry.SLD.Audit

#check @jordanProd
#check @IsSLD
#check @sldFisherInner

#print axioms sldFisherInner_self_commuting
#print axioms sldFisher_diagonal_pos_semidef

/- Similarity invariance is not declared by this owner; the audited results
are the self-commuting trace identity and diagonal positive-semidefinite case. -/

end InfoGeometry.QuantumGeometry.SLD.Audit
