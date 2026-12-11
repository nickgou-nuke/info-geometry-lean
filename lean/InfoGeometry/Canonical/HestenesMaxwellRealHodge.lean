/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HestenesMaxwellSelfDualField
import InfoGeometry.Algebra.LinearInvolutionProjectors
import Mathlib.Tactic.Module

/-!
# Real Lorentzian Hodge readouts and their honest doubled projectors

The existing native bivector map is right Clifford multiplication by the
volume element. Its square is minus identity. Consequently the real maps
`(id + hodgeBivector)/2` and `(id - hodgeBivector)/2` have idempotence defect
`-id/2`; neither is idempotent on a nonzero bivector.

On the explicitly enlarged real carrier consisting of two bivectors, the
map `(F,G) ↦ (-hodgeBivector G, hodgeBivector F)` squares to identity.
The existing `LinearInvolutionProjectors` API then supplies genuine
complementary projectors. This doubled space is not identified with the
original single Faraday field. No complex scalar, field equation, physical
parity action, or analytic Hodge decomposition is introduced.

The assumptions on the Clifford volume and spacetime generators are exactly
those of `HestenesMaxwellSelfDualField` and `HestenesBivectorCarrier`.
-/

noncomputable section

namespace InfoGeometry.Canonical.HestenesMaxwellRealHodge

open CliffordAlgebra
open InfoGeometry.Canonical.CliffordParity
open InfoGeometry.Canonical.HestenesBivectorCarrier
open InfoGeometry.Canonical.HestenesMaxwell
open InfoGeometry.Algebra.LinearInvolutionProjectors

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (Q : QuadraticForm ℝ M) [HasVolumeElement ℝ M Q] [HasSpacetimeBasis Q]

/-- The existing Faraday field as an element of its actual bivector submodule. -/
def faradayVector (F : FaradayBivector Q) : Bivector13 Q :=
  ⟨F.F, F.is_bivector⟩

/-- Pointwise form of the existing native Hodge square law. -/
theorem hodgeBivector_sq_apply (F : Bivector13 Q) :
    hodgeBivector Q (hodgeBivector Q F) = -F := by
  exact LinearMap.congr_fun (hodgeBivector_comp_self Q) F

/-- The real positive half-readout, which is not an eigenspace projector. -/
def hodgeHalfPlus : Bivector13 Q →ₗ[ℝ] Bivector13 Q :=
  plus (hodgeBivector Q) (1 / 2 : ℝ)

/-- The real negative half-readout, which is not an eigenspace projector. -/
def hodgeHalfMinus : Bivector13 Q →ₗ[ℝ] Bivector13 Q :=
  minus (hodgeBivector Q) (1 / 2 : ℝ)

theorem hodgeHalfPlus_faraday (F : FaradayBivector Q) :
    (hodgeHalfPlus Q (faradayVector Q F) : CliffordAlgebra Q) =
      (1 / 2 : ℝ) • selfDualField Q F := rfl

theorem hodgeHalfMinus_faraday (F : FaradayBivector Q) :
    (hodgeHalfMinus Q (faradayVector Q F) : CliffordAlgebra Q) =
      (1 / 2 : ℝ) • antiSelfDualField Q F := rfl

/-- The exact obstruction to treating the real positive readout as a projector. -/
theorem hodgeHalfPlus_defect (F : Bivector13 Q) :
    hodgeHalfPlus Q (hodgeHalfPlus Q F) - hodgeHalfPlus Q F =
      (-1 / 2 : ℝ) • F := by
  change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (F + hodgeBivector Q F) +
      hodgeBivector Q ((1 / 2 : ℝ) • (F + hodgeBivector Q F))) -
      (1 / 2 : ℝ) • (F + hodgeBivector Q F) = (-1 / 2 : ℝ) • F
  rw [map_smul, map_add, hodgeBivector_sq_apply]
  module

/-- The negative real readout has the same nonzero idempotence defect. -/
theorem hodgeHalfMinus_defect (F : Bivector13 Q) :
    hodgeHalfMinus Q (hodgeHalfMinus Q F) - hodgeHalfMinus Q F =
      (-1 / 2 : ℝ) • F := by
  change (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (F - hodgeBivector Q F) -
      hodgeBivector Q ((1 / 2 : ℝ) • (F - hodgeBivector Q F))) -
      (1 / 2 : ℝ) • (F - hodgeBivector Q F) = (-1 / 2 : ℝ) • F
  rw [map_smul, map_sub, hodgeBivector_sq_apply]
  module

theorem hodgeHalfPlus_idempotent_iff (F : Bivector13 Q) :
    hodgeHalfPlus Q (hodgeHalfPlus Q F) = hodgeHalfPlus Q F ↔ F = 0 := by
  constructor
  · intro h
    have hdefect := hodgeHalfPlus_defect Q F
    rw [h, sub_self] at hdefect
    exact (smul_eq_zero.mp hdefect.symm).resolve_left (by norm_num)
  · rintro rfl
    simp only [map_zero]

theorem hodgeHalfMinus_idempotent_iff (F : Bivector13 Q) :
    hodgeHalfMinus Q (hodgeHalfMinus Q F) = hodgeHalfMinus Q F ↔ F = 0 := by
  constructor
  · intro h
    have hdefect := hodgeHalfMinus_defect Q F
    rw [h, sub_self] at hdefect
    exact (smul_eq_zero.mp hdefect.symm).resolve_left (by norm_num)
  · rintro rfl
    simp only [map_zero]

/-- The two real readouts still reconstruct the original bivector. -/
theorem hodgeHalfPlus_add_hodgeHalfMinus :
    hodgeHalfPlus Q + hodgeHalfMinus Q = LinearMap.id := by
  exact plus_add_minus (by norm_num)

/-- An explicitly enlarged carrier: a pair of actual real Clifford bivectors. -/
abbrev DoubledBivector := Bivector13 Q × Bivector13 Q

/-- Combining the Lorentzian Hodge rotation with a real pair rotation gives an involution. -/
def doubledHodge : DoubledBivector Q →ₗ[ℝ] DoubledBivector Q where
  toFun X := (-hodgeBivector Q X.2, hodgeBivector Q X.1)
  map_add' X Y := by
    apply Prod.ext
    · change -(hodgeBivector Q (X.2 + Y.2)) =
        -hodgeBivector Q X.2 + -hodgeBivector Q Y.2
      rw [map_add, neg_add]
    · exact map_add (hodgeBivector Q) X.1 Y.1
  map_smul' r X := by
    apply Prod.ext
    · change -(hodgeBivector Q (r • X.2)) = r • (-hodgeBivector Q X.2)
      rw [map_smul, smul_neg]
    · exact map_smul (hodgeBivector Q) r X.1

@[simp] theorem doubledHodge_apply (F G : Bivector13 Q) :
    doubledHodge Q (F, G) = (-hodgeBivector Q G, hodgeBivector Q F) := rfl

theorem doubledHodge_comp_self :
    (doubledHodge Q).comp (doubledHodge Q) = LinearMap.id := by
  apply LinearMap.ext
  intro X
  apply Prod.ext
  · change -(hodgeBivector Q (hodgeBivector Q X.1)) = X.1
    rw [hodgeBivector_sq_apply, neg_neg]
  · change hodgeBivector Q (-hodgeBivector Q X.2) = X.2
    rw [map_neg, hodgeBivector_sq_apply, neg_neg]

/-- The honest positive real projector on the doubled carrier. -/
def doubledPlus : DoubledBivector Q →ₗ[ℝ] DoubledBivector Q :=
  plus (doubledHodge Q) (1 / 2 : ℝ)

/-- The honest negative real projector on the doubled carrier. -/
def doubledMinus : DoubledBivector Q →ₗ[ℝ] DoubledBivector Q :=
  minus (doubledHodge Q) (1 / 2 : ℝ)

theorem doubledPlus_add_doubledMinus :
    doubledPlus Q + doubledMinus Q = LinearMap.id := by
  exact plus_add_minus (by norm_num)

theorem doubledPlus_sub_doubledMinus :
    doubledPlus Q - doubledMinus Q = doubledHodge Q := by
  exact plus_sub_minus (by norm_num)

theorem doubledPlus_idempotent :
    (doubledPlus Q).comp (doubledPlus Q) = doubledPlus Q := by
  exact plus_comp_plus (by norm_num) (doubledHodge_comp_self Q)

theorem doubledMinus_idempotent :
    (doubledMinus Q).comp (doubledMinus Q) = doubledMinus Q := by
  exact minus_comp_minus (by norm_num) (doubledHodge_comp_self Q)

theorem doubledPlus_comp_doubledMinus :
    (doubledPlus Q).comp (doubledMinus Q) = 0 := by
  exact plus_comp_minus (doubledHodge_comp_self Q)

theorem doubledMinus_comp_doubledPlus :
    (doubledMinus Q).comp (doubledPlus Q) = 0 := by
  exact minus_comp_plus (doubledHodge_comp_self Q)

theorem doubledHodge_doubledPlus :
    (doubledHodge Q).comp (doubledPlus Q) = doubledPlus Q := by
  exact involution_mul_plus (doubledHodge_comp_self Q)

theorem doubledHodge_doubledMinus :
    (doubledHodge Q).comp (doubledMinus Q) = -doubledMinus Q := by
  exact involution_mul_minus (doubledHodge_comp_self Q)

end InfoGeometry.Canonical.HestenesMaxwellRealHodge

end
