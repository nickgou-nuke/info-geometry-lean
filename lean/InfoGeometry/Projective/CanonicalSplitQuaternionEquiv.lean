/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitCayleyDicksonEquiv
import InfoGeometry.Projective.SplitQuaternionMatrix

set_option autoImplicit false

/-!
# Concrete bridge between the two split-quaternion matrix models

The canonical carrier is Mathlib's `QuaternionAlgebra ℝ (-1) 0 1`; the
projective carrier is the repository's coordinate structure. Both have proved
algebra equivalences with the same real matrix algebra. Composing those
equivalences constructs the cross-carrier equivalence and fixes its coordinate
convention. This does not identify either carrier with a Penrose network,
amplituhedron, or DAG.
-/

namespace InfoGeometry.Projective.CanonicalSplitQuaternionEquiv

open InfoGeometry.Canonical.SplitCayleyDicksonEquiv

/-- The canonical quaternion carrier transported through `M₂(ℝ)` to the
projective coordinate carrier. -/
noncomputable def canonicalToProjectiveSplitQuaternion :
    InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion ≃ₐ[ℝ]
      InfoGeometry.Projective.SplitQuaternion :=
  InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix.trans
    InfoGeometry.Projective.splitQuaternionAlgEquivMatrix.symm

/-- Under the constructed equivalence, the projective matrix realization is
exactly the canonical quaternion matrix realization. -/
theorem projective_matrix_eq_canonical_matrix
    (q : InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) :
    InfoGeometry.Projective.splitQuaternionToMatrixQ
        (canonicalToProjectiveSplitQuaternion q) =
      InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionToMatrix q := by
  change InfoGeometry.Projective.splitQuaternionAlgEquivMatrix
      (InfoGeometry.Projective.splitQuaternionAlgEquivMatrix.symm
        (InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionEquivMatrix q)) = _
  exact InfoGeometry.Projective.splitQuaternionAlgEquivMatrix.apply_symm_apply _

/-- Determinants agree because the constructed carrier map intertwines the
actual matrix realizations. -/
theorem determinant_preserved_by_carrier_equiv
    (q : InfoGeometry.Canonical.SplitCayleyDicksonEquiv.SplitQuaternion) :
    (InfoGeometry.Projective.splitQuaternionToMatrixQ
        (canonicalToProjectiveSplitQuaternion q)).det =
      Matrix.det
        (InfoGeometry.Canonical.SplitCayleyDicksonEquiv.splitQuaternionToMatrix q) := by
  rw [projective_matrix_eq_canonical_matrix]

end InfoGeometry.Projective.CanonicalSplitQuaternionEquiv
