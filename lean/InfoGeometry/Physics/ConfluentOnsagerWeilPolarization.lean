/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantReflectionWeilTransport
import InfoGeometry.Physics.ConfluentMellinPronyWeil

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ConfluentOnsagerWeilPolarization

open InfoGeometry.Canonical
open ReflectionWeilPolarization HermitianBKMSynthesis KuboMoriBogoliubov
open ConfluentMellinPronyWeil ConfluentHankelGeometry
open InfoGeometry.Physics.GeneralizedWeilBilinear

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℂ

theorem bkm_symm (rho : FaithfulDensityState n) (X Y : Mat) :
    realBKM rho X Y=realBKM rho Y X := by
  have h := congrArg Complex.re (hermitian_symm rho X Y)
  simpa only [hermitian_re,Complex.star_def,Complex.conj_re] using h

theorem bkm_add_right (rho : FaithfulDensityState n) (X Y Z : Mat) :
    realBKM rho X (Y+Z)=realBKM rho X Y+realBKM rho X Z := by
  simpa only [hermitian_re,Complex.add_re] using
    congrArg Complex.re (hermitian_add_right rho X Y Z)

theorem bkm_smul_right (rho : FaithfulDensityState n) (X Y : Mat) (a : ℝ) :
    realBKM rho X (a • Y)=a • realBKM rho X Y := by
  have he : (a : ℂ) • Y = a • Y := by
    change (algebraMap ℝ ℂ a) • Y = a • Y
    exact algebraMap_smul ℂ a Y
  have h := congrArg Complex.re (hermitian_smul_right rho X Y (a : ℂ))
  simpa only [he,hermitian_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,smul_eq_mul] using h

/-- Real bilinear susceptibility on the realification of the complex matrix
space. No complex bilinearity is asserted for the Hermitian pairing. -/
def bkmForm (rho : FaithfulDensityState n) : Form Mat where
  toFun X :=
    { toFun := realBKM rho X
      map_add' := bkm_add_right rho X
      map_smul' := fun a Y => bkm_smul_right rho X Y a }
  map_add' X Y := by
    ext Z
    change realBKM rho (X+Y) Z=realBKM rho X Z+realBKM rho Y Z
    rw [bkm_symm rho (X+Y) Z,bkm_add_right,bkm_symm rho Z X,bkm_symm rho Z Y]
  map_smul' a X := by
    ext Z
    change realBKM rho (a • X) Z=a • realBKM rho X Z
    rw [bkm_symm rho (a • X) Z,bkm_smul_right,bkm_symm rho Z X]

theorem bkmForm_apply (rho : FaithfulDensityState n) (X Y : Mat) :
    bkmForm rho X Y=realBKM rho X Y := rfl

variable {I : Type*} [Fintype I]

def stageGram (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (m : Fin F.length) :
    Form (I → ℂ) :=
  pullback (bkmForm rho) ((sample F m).restrictScalars ℝ)

def polarizedWeil (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (sigma : I → I)
    (m : Fin F.length) : Form (I → ℂ) :=
  symmetric (stageGram rho F m) ((reflect sigma).restrictScalars ℝ)

theorem stageGram_apply (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (m : Fin F.length) (x y : I → ℂ) :
    stageGram rho F m x y=realBKM rho (sample F m x) (sample F m y) := rfl

theorem polarizedWeil_diagonal (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (sigma : I → I)
    (m : Fin F.length) (x : I → ℂ) :
    polarizedWeil rho F sigma m x x =
      SynthesisFaithfulnessCriterion.twisted (realBKM rho) (sample F m) (reflect sigma) x := by
  rw [polarizedWeil,symmetric_diagonal]
  rfl

theorem polarizedWeil_signed (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (sigma : I → I)
    (m : Fin F.length) (x y : I → ℂ) :
    let T := (reflect sigma).restrictScalars ℝ
    polarizedWeil rho F sigma m x y =
      realBKM rho (sample F m (even T x)) (sample F m (even T y)) -
      realBKM rho (sample F m (odd T x)) (sample F m (odd T y)) := by
  dsimp only
  unfold polarizedWeil
  rw [signed_bilinear _ (fun x y => bkm_symm rho (sample F m x) (sample F m y))]
  rfl

/-- Genuine combined Mellin samples: no order-by-order observability
assumption is needed beyond the existing confluent packet theorem. -/
theorem combined_polarized_positive_iff (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (hn : ∀ i,F.node i≠0)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (hv : ∀ i,sigma i≠i→F.seed i≠0∨F.seed (sigma i)≠0) :
    (∀ m x,0≤polarizedWeil rho F sigma m x x) ↔ reflect sigma=LinearMap.id := by
  simp only [polarizedWeil_diagonal]
  exact combined_bkm_positivity_iff rho F hn sigma hs hv

/-- Adapter for a supplied centered Fréchet Hessian identity: polarization
commutes with replacing the pulled-back susceptibility by its Hessian.
No new differentiation theorem is assumed to have been proved here. -/
theorem centered_hessian_polarization (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (sigma : I → I)
    (m : Fin F.length) (H : Form (I → ℂ))
    (hH : ∀ x y,H x y=realBKM rho (sample F m x) (sample F m y))
    (x y : I → ℂ) :
    polarizedWeil rho F sigma m x y =
      (H x (reflect sigma y)+H y (reflect sigma x))/2 := by
  rw [polarizedWeil,symmetric_apply,hH,hH]
  rfl

theorem conditional_weil_reflection {Test : Type*} (rho : FaithfulDensityState n)
    (F : ConfluentSpectralFunctional.Packet ℂ Mat I) (hn : ∀ i,F.node i≠0)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (hv : ∀ i,sigma i≠i→F.seed i≠0∨F.seed (sigma i)≠0)
    (Weil : Test → ℝ)
    (E : ArithmeticExplicitFormulaNormalization.OddTestRealization
      (reflect sigma) (sample F) (fun _ => realBKM rho) Weil)
    (hw : ∀ g,0≤Weil g) : reflect sigma=LinearMap.id :=
  combined_weil_reflection rho F hn sigma hs hv Weil E hw

end InfoGeometry.Physics.ConfluentOnsagerWeilPolarization
