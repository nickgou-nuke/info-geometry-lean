/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Nuclear.WignerSouriauContractionBridge
import InfoGeometry.Nuclear.WignerDMatrixProjectionBridge

/-!
# Axiom Audit for Wigner–Souriau Contraction & Erlangen 2.0 Angular Momentum Projection

Runs `#print axioms` on all primary exported theorems and supporting declarations
across:
- `InfoGeometry.Nuclear.WignerSouriauContractionBridge`
- `InfoGeometry.Nuclear.WignerDMatrixProjectionBridge`

Permitted foundational axioms are strictly `{propext, Classical.choice, Quot.sound}`
(or subsets thereof), with zero `sorryAx` or custom axioms.
-/

open InfoGeometry.Nuclear

-- Module 1: WignerSouriauContractionBridge
#print axioms WignerSouriauContractionBridge.wignerCharacterSum
#print axioms WignerSouriauContractionBridge.wignerCharacterSum_neg
#print axioms WignerSouriauContractionBridge.wignerCharacterSum_one_eq
#print axioms WignerSouriauContractionBridge.wigner_character_zero
#print axioms WignerSouriauContractionBridge.inonuWignerCommutator
#print axioms WignerSouriauContractionBridge.norm_inonuWignerCommutator
#print axioms WignerSouriauContractionBridge.inonu_wigner_contraction_limit
#print axioms WignerSouriauContractionBridge.so3Lx
#print axioms WignerSouriauContractionBridge.so3Ly
#print axioms WignerSouriauContractionBridge.so3Lz
#print axioms WignerSouriauContractionBridge.so3_comm_xy
#print axioms WignerSouriauContractionBridge.e2Px
#print axioms WignerSouriauContractionBridge.e2Py
#print axioms WignerSouriauContractionBridge.poincareCasimir1
#print axioms WignerSouriauContractionBridge.poincareCasimir2
#print axioms WignerSouriauContractionBridge.pauli_lubanski_casimir_ratio
#print axioms WignerSouriauContractionBridge.souriauWignerPartition
#print axioms WignerSouriauContractionBridge.souriauWignerMassieu
#print axioms WignerSouriauContractionBridge.souriauWignerPartition_zero_omega
#print axioms WignerSouriauContractionBridge.souriauWignerPartition_pos

-- Module 2: WignerDMatrixProjectionBridge
#print axioms WignerDMatrixProjectionBridge.rodriguesPoly
#print axioms WignerDMatrixProjectionBridge.wignerJacobiPoly
#print axioms WignerDMatrixProjectionBridge.wignerDSmallT
#print axioms WignerDMatrixProjectionBridge.wignerDSmall
#print axioms WignerDMatrixProjectionBridge.wignerDMatrix
#print axioms WignerDMatrixProjectionBridge.wignerOrthogonalityIntegral
#print axioms WignerDMatrixProjectionBridge.gaussLegendre2Rule
#print axioms WignerDMatrixProjectionBridge.wignerQuadratureSum
#print axioms WignerDMatrixProjectionBridge.wignerQuadratureSum_eq_integral
#print axioms WignerDMatrixProjectionBridge.projectionNormFactor
#print axioms WignerDMatrixProjectionBridge.wignerOrthogonality_same
#print axioms WignerDMatrixProjectionBridge.wignerOrthogonality_diff_MK
#print axioms WignerDMatrixProjectionBridge.wignerOrthogonality_diff_J
#print axioms WignerDMatrixProjectionBridge.projectionNormFactor_cancel
