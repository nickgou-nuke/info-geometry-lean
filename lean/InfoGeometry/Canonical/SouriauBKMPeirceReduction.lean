/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OneillPeirceCurvature
import InfoGeometry.Canonical.KuboMoriBogoliubovPositiveForm

/-!
# Souriau BKM Peirce Reduction

Centered thermodynamic score susceptibility in the Bogoliubov-Kubo-Mori metric and its
O'Neill-Peirce curvature reduction on Lie-algebraic score models.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauBKMPeirceReduction
open KuboMoriBogoliubov
open CoarseGrainedOrbitFibration OneillMetricReduction OneillPeirceCurvature

section Centered
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- Mean score, using the normalized identity observable in the BKM
metric of the existing faithful density state. -/
def meanScore (rho : FaithfulDensityState n) : Mat →ₗ[ℝ] ℝ :=
  rho.bkmBilinForm 1

theorem mean_identity (rho : FaithfulDensityState n) :
    meanScore rho 1=1 := rho.bkmBilinForm_one_one

def center (rho : FaithfulDensityState n) : Mat →ₗ[ℝ] Mat where
  toFun X := X - meanScore rho X • (1 : Mat)
  map_add' X Y := by rw [map_add,add_smul]; abel
  map_smul' a X := by simp [smul_sub,map_smul,smul_smul,mul_comm]

theorem mean_center_zero (rho : FaithfulDensityState n) (X : Mat) :
    meanScore rho (center rho X)=0 := by
  change meanScore rho (X-meanScore rho X • (1 : Mat))=0
  rw [map_sub,map_smul,mean_identity,smul_eq_mul,mul_one,sub_self]

theorem center_idempotent (rho : FaithfulDensityState n) (X : Mat) :
    center rho (center rho X)=center rho X := by
  change center rho X-meanScore rho (center rho X) • (1 : Mat)=center rho X
  rw [mean_center_zero,zero_smul,sub_zero]

/-- Covariance form of centered scores. This is the finite algebraic
response, not itself a proof of analytic differentiation of log Z. -/
def susceptibility (rho : FaithfulDensityState n) : LinearMap.BilinForm ℝ Mat :=
  SynthesisQuotientGeometry.pullback rho.bkmBilinForm (center rho)

theorem susceptibility_identity (rho : FaithfulDensityState n) (X Y : Mat) :
    susceptibility rho X Y =
      rho.bkmBilinForm X Y-meanScore rho X*meanScore rho Y := by
  change rho.bkmBilinForm (X-meanScore rho X • (1 : Mat))
    (Y-meanScore rho Y • (1 : Mat))=_
  have hs : rho.bkmBilinForm X 1 = rho.bkmBilinForm 1 X :=
    rho.bkm_metric_symmetry X 1
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    rho.bkmBilinForm_one_one,hs]
  unfold meanScore
  ring


theorem susceptibility_nonneg (rho : FaithfulDensityState n) (X : Mat) :
    0 ≤ susceptibility rho X X := by
  change 0 ≤ rho.bkmBilinForm (center rho X) (center rho X)
  exact rho.bkmInnerProduct_nonneg _

theorem susceptibility_zero_iff_scalar (rho : FaithfulDensityState n) (X : Mat) :
    susceptibility rho X X=0 ↔ X=meanScore rho X • (1 : Mat) := by
  rw [susceptibility,SynthesisQuotientGeometry.quadratic_zero_iff _
    rho.bkmBilinForm_pos]
  exact sub_eq_zero

end Centered

section Reduction
variable {E : Type*} [LieRing E] [Module ℝ E] [LieAlgebra ℝ E]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- BKM pullback on any Lie-algebra model of thermodynamic scores.
The supplied Reduction entails positivity on E, hence excludes unremoved
scalar or synthesis-kernel directions. -/
theorem souriau_kubo_mori_oneill_peirce
    (rho : FaithfulDensityState n) (S : E →ₗ[ℝ] Matrix n n ℝ)
    (C : OrthogonalCoarseGraining
      (SynthesisQuotientGeometry.pullback (susceptibility rho) S))
    (R : Reduction (SynthesisQuotientGeometry.pullback (susceptibility rho) S) C)
    (x y : E) (hx : C.P x=x) (hy : C.P y=y) :
    susceptibility rho (S (R.horizontalCurvature x y y)) (S x) =
      susceptibility rho (S (R.fullCurvature x y y)) (S x) +
        3*susceptibility rho (S (grassmannCurvature R x y y)) (S x) :=
  oneill_peirce_reduction_correspondence R x y hx hy

end Reduction
end InfoGeometry.Canonical.SouriauBKMPeirceReduction
