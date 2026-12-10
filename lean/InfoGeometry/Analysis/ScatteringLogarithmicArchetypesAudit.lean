/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.HadamardFactorLogDerivBridge
import InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge
import InfoGeometry.Analysis.PlanarStrainVorticity
import InfoGeometry.Canonical.SouriauMatrixTransposeParity

/-!
# Axiom audit for the finite scattering/arithmetic corrections

This file records the kernel axiom dependencies of the two new finite
identities. It makes no assertion about infinite products, analytic
continuation, scattering representations, or Euler blowup.
-/

#print axioms InfoGeometry.Analysis.GenuineHadamard.hadamard_genusOne_factor_log_deriv
#print axioms InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.vonMangoldt_has_no_dirichlet_convolution_right_inverse
#print axioms InfoGeometry.Canonical.SouriauMatrixTransposeParity.symmetric_skew_anticommutator_transpose
#print axioms InfoGeometry.Canonical.SouriauMatrixTransposeParity.symmetric_skew_commutator_transpose
#print axioms InfoGeometry.Analysis.PlanarStrainVorticity.planar_anticommutator_eq_trace_smul
#print axioms InfoGeometry.Analysis.PlanarStrainVorticity.planar_anticommutator_eq_zero_of_trace_zero
