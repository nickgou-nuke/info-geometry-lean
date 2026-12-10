/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable
import InfoGeometry.Lie.SplitOctonionCircularZ3Grading
import InfoGeometry.Lie.SplitOctonionEllCircularOperatorCoordinates

set_option autoImplicit false

/-! Kernel axiom audit for the existing circular-basis multiplication,
grading, associator, and operator-transport results. The earlier span-generation
names are not declarations in the current owners and are intentionally not
reported as proved here. -/

#print axioms
  InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable.cartesianZorn_rootPlus_mul_rootMinus_delta
#print axioms
  InfoGeometry.Lie.SplitOctonionCircularMultiplicationTable.cartesianZorn_rootMinus_mul_rootPlus_delta
#print axioms
  InfoGeometry.Lie.SplitOctonionCircularZ3Grading.rootPlus_mul_rootMinus_eq_ite
#print axioms
  InfoGeometry.Lie.SplitOctonionCircularZ3Grading.rootMinus_mul_rootPlus_eq_ite
#print axioms
  InfoGeometry.Lie.SplitOctonionCircularZ3Grading.rootPlus_associator_zero_one_two
#print axioms
  InfoGeometry.Lie.SplitOctonionEllCircularOperatorCoordinates.ellCircularToCartesianCoordinates_basis
#print axioms
  InfoGeometry.Lie.SplitOctonionEllCircularOperatorCoordinates.ellCircularToCartesian_intertwines_leftRegular
#print axioms
  InfoGeometry.Lie.SplitOctonionEllCircularOperatorCoordinates.ellCircularToCartesian_intertwines_regularJ_doubleComm
