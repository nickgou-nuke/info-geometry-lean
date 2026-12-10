/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
import Mathlib.LinearAlgebra.Isomorphisms
set_option autoImplicit false

/-!
# The nuclear overlap radical quotient as the physical image range

For the configuration map `B : M →L[ℝ] H`, the collective overlap form is
`(x,y) ↦ ⟪B x, B y⟫`. Its radical is `ker B`; the quotient therefore identifies
with the actual range of `B`. This owner proves that the native positive inner
product on the overlap quotient is exactly the subspace inner product on that
range. It does not identify this quotient with an algebraic GNS quotient: such
an identification additionally needs a *-algebra map and a state-preserving
compatibility theorem, which the nuclear pair-coordinate map does not currently
provide.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearOverlapQuotientRangeBridge

open InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian

variable {M H : Type*}
variable [NormedAddCommGroup M] [InnerProductSpace ℝ M]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The first-isomorphism map from the overlap-radical quotient to the
configuration image. It is induced by the physical map `B`, after identifying
the overlap radical with `ker B`. -/
def overlapQuotientRangeEquiv (B : M →L[ℝ] H) :
    (M ⧸ LinearMap.ker (overlapBilinForm B)) ≃ₗ[ℝ] LinearMap.range B.toLinearMap := by
  exact (LinearMap.ker (overlapBilinForm B)).quotEquivOfEq
      (LinearMap.ker B.toLinearMap) (ker_overlapBilinForm_eq_ker_B B) |>.trans
    B.toLinearMap.quotKerEquivRange

@[simp]
theorem overlapQuotientRangeEquiv_mk (B : M →L[ℝ] H) (x : M) :
    overlapQuotientRangeEquiv B (Submodule.Quotient.mk x) =
      ⟨B x, ⟨x, rfl⟩⟩ := by
  apply Subtype.ext
  change B.toLinearMap.quotKerEquivRange (Submodule.Quotient.mk x) = B x
  exact LinearMap.quotKerEquivRange_apply_mk _ _

/-- The first-isomorphism equivalence preserves the positive inner product
constructed on the radical quotient and the inherited inner product on the
actual configuration range. -/
theorem overlapQuotientRangeEquiv_preserves_inner (B : M →L[ℝ] H)
    (x y : M ⧸ LinearMap.ker (overlapBilinForm B)) :
    (overlapQuotientInnerProductCore B).inner x y =
      inner ℝ (overlapQuotientRangeEquiv B x : H)
        (overlapQuotientRangeEquiv B y : H) := by
  refine Submodule.Quotient.induction_on _ x fun x => ?_
  refine Submodule.Quotient.induction_on _ y fun y => ?_
  rw [overlapQuotientInnerProductCore,
    InfoGeometry.LinearAlgebra.PositiveRadicalQuotient.innerProductCore_inner_mk
      (overlapBilinForm B) (overlapBilinForm_isSymm B) (overlapBilinForm_nonneg B)]
  simp [overlapBilinForm_apply, overlapQuotientRangeEquiv]

end InfoGeometry.Physics.NuclearOverlapQuotientRangeBridge
