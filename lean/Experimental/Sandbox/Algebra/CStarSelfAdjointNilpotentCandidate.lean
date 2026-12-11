/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.Basic

set_option autoImplicit false

/-!
# Self-adjoint square-zero elements in C⋆-algebras

The proof uses the C⋆ identity's exact faithfulness law
`star x * x = 0 ↔ x = 0`. It concerns square-zero elements and makes no
claim about arbitrary nilpotents in non-self-adjoint or indefinite settings.
-/

namespace InfoGeometry.Experimental.CStarSelfAdjointNilpotent

/-- A self-adjoint square-zero element of a C⋆-algebra is zero. -/
theorem selfAdjoint_square_zero_eq_zero
    {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    (x : A) (hstar : star x = x) (hsquare : x * x = 0) : x = 0 := by
  apply (CStarRing.star_mul_self_eq_zero_iff x).mp
  simpa only [hstar] using hsquare

end InfoGeometry.Experimental.CStarSelfAdjointNilpotent
