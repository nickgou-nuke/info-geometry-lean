/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeKleinCurvatureForms
import InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace InfoGeometry.Canonical.KleinCircleConnectionIndex

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
open InfoGeometry.Canonical.PrimeKleinCurvatureForms
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open CategoryTheory groupCohomology
open scoped Interval
open scoped InfoGeometry.Topology.KleinDeckRepresentation

/-- Real lift of a phase, normalized to period one. -/
def phaseLift (k : ℤ) (g : KleinGroup) (x : Plane) : ℝ :=
  -(k : ℝ) * (transverseCoordinate g : ℝ) * x.2

def seamCocycle (k : ℤ) (g h : KleinGroup) : ℤ :=
  -k * transverseCoordinate g * glideCoordinate h

def seamCorrection (k : ℤ) (g : KleinGroup) : ℤ :=
  k * glideCoordinate g * transverseCoordinate g

theorem phase_defect (k : ℤ) (g h : KleinGroup) (x : Plane) :
    phaseLift k g (deckPoint h x) + (orientation g : ℝ) * phaseLift k h x -
      phaseLift k (g*h) x = (seamCocycle k g h : ℝ) := by
  unfold phaseLift deckPoint seamCocycle
  rw [transverse_mul]
  push_cast
  ring

theorem seam_comparison (k : ℤ) (g h : KleinGroup) :
    seamCocycle k g h - latticeCocycle k g h =
      orientation g * seamCorrection k h - seamCorrection k (g*h) +
        seamCorrection k g := by
  simp only [seamCocycle, latticeCocycle, seamCorrection, glide_mul, transverse_mul]
  ring

theorem seam_cocycle_law (k : ℤ) (g h j : KleinGroup) :
    seamCocycle k (g*h) j + seamCocycle k g h =
      orientation g * seamCocycle k h j + seamCocycle k g (h*j) := by
  simp only [seamCocycle, transverse_mul, glide_mul]
  ring

def nativeSeamCocycle (k : ℤ) : cocycles₂ OrientationCoefficients :=
  ⟨fun p => seamCocycle k p.1 p.2,
    (mem_cocycles₂_iff _).2 (fun g h j => seam_cocycle_law k g h j)⟩

theorem seam_class (k : ℤ) :
    H2π OrientationCoefficients (nativeSeamCocycle k) = integralClass k := by
  change H2π OrientationCoefficients (nativeSeamCocycle k) =
    H2π OrientationCoefficients (nativeIntegralCocycle k)
  rw [H2π_eq_iff]
  refine ⟨seamCorrection k, ?_⟩
  funext p
  exact (seam_comparison k p.1 p.2).symm

/-- The factor on the actual circle ℝ/ℤ, rather than a positive-real line. -/
def phase (k : ℤ) (g : KleinGroup) (x : Plane) : AddCircle (1 : ℝ) :=
  (phaseLift k g x : AddCircle (1 : ℝ))

theorem phase_law (k : ℤ) (g h : KleinGroup) (x : Plane) :
    phase k g (deckPoint h x) + orientation g • phase k h x =
      phase k (g*h) x := by
  apply sub_eq_zero.mp
  unfold phase
  rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, ← AddCircle.coe_sub]
  rw [zsmul_eq_mul, phase_defect]
  apply (AddCircle.coe_eq_zero_iff _).2
  exact ⟨seamCocycle k g h, by simp [zsmul_eq_mul]⟩

/-- The actual twisted circle cover and its affine action. -/
abbrev CircleCover := Plane × AddCircle (1 : ℝ)

def circleAction (k : ℤ) (g : KleinGroup) (q : CircleCover) : CircleCover :=
  (deckPoint g q.1, phase k g q.1 + orientation g • q.2)

theorem circle_action_mul (k : ℤ) (g h : KleinGroup) (q : CircleCover) :
    circleAction k (g*h) q = circleAction k g (circleAction k h q) := by
  apply Prod.ext
  · exact deckPoint_mul g h q.1
  · change phase k (g*h) q.1 + orientation (g*h) • q.2 =
      phase k g (deckPoint h q.1) +
        orientation g • (phase k h q.1 + orientation h • q.2)
    rw [orientation_mul, smul_add, mul_smul, ← add_assoc, phase_law]

theorem circle_action_one (k : ℤ) (q : CircleCover) :
    circleAction k 1 q = q := by
  have hr : glideCoordinate 1 = 0 := by unfold glideCoordinate; rw [map_one]; rfl
  have hs : transverseCoordinate 1 = 0 := by unfold transverseCoordinate; rw [map_one]; rfl
  have he : orientation 1 = 1 := by
    unfold orientation
    rw [hr]
    rfl
  rcases q with ⟨⟨x,y⟩,z⟩
  simp [circleAction, deckPoint, phase, phaseLift, hr, hs, he]

/-- A native multiplicative action; no global competing instance is installed. -/
@[instance_reducible] def circleMulAction (k : ℤ) : MulAction KleinGroup CircleCover where
  smul := circleAction k
  one_smul := circle_action_one k
  mul_smul := circle_action_mul k

/-- The local normalized connection A=f(x)dy. Its seam law is derived
from integer-affine equivariance of f. -/
structure SeamProfile (k : ℤ) where
  coeff : ℝ → ℝ
  slope : ℝ → ℝ
  deriv : ∀ t, HasDerivAt coeff (slope t) t
  continuousSlope : Continuous slope
  affine : ∀ (g : KleinGroup) (t : ℝ),
    coeff ((orientation g : ℝ)*t + (transverseCoordinate g : ℝ)) =
      (orientation g : ℝ)*coeff t - (k : ℝ)*(transverseCoordinate g : ℝ)

def localConnection {k : ℤ} (P : SeamProfile k) (x : Plane) : Plane →L[ℝ] ℝ :=
  P.coeff x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem connection_seam {k : ℤ} (P : SeamProfile k) (g : KleinGroup) (x v : Plane) :
    localConnection P (deckPoint g x) (deckTangent g v) =
      (orientation g : ℝ) * localConnection P x v +
        fderiv ℝ (phaseLift k g) x v := by
  have hd : HasFDerivAt (phaseLift k g)
      ((-(k : ℝ)*(transverseCoordinate g : ℝ)) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.const_smul (-(k : ℝ)*(transverseCoordinate g : ℝ))
  rw [hd.fderiv]
  change P.coeff ((orientation g : ℝ)*x.1 + (transverseCoordinate g : ℝ))*v.2 =
    (orientation g : ℝ)*(P.coeff x.1*v.2) + (-(k : ℝ)*(transverseCoordinate g : ℝ))*v.2
  rw [P.affine]
  ring

def localCurvature {k : ℤ} (P : SeamProfile k) (x u v : Plane) : ℝ :=
  fderiv ℝ (fun z => localConnection P z v) x u -
  fderiv ℝ (fun z => localConnection P z u) x v

theorem local_curvature {k : ℤ} (P : SeamProfile k) (x u v : Plane) :
    localCurvature P x u v = P.slope x.1*(u.1*v.2-u.2*v.1) := by
  have hd (w : Plane) : HasFDerivAt (fun z => localConnection P z w)
      ((P.slope x.1*w.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
    ((P.deriv x.1).mul_const w.2).comp_hasFDerivAt x
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  unfold localCurvature
  rw [(hd v).fderiv, (hd u).fderiv]
  change (P.slope x.1*v.2)*u.1 - (P.slope x.1*u.2)*v.1 = _
  ring

/-- Oriented double-cover period, using cycle order (a²,b) = (y,x).
The curvature evaluated on (∂y,∂x) is -slope. -/
def coverIntegral {k : ℤ} (P : SeamProfile k) : ℝ :=
  -2 * (∫ t in (0:ℝ)..1, P.slope t)

theorem translation_jump {k : ℤ} (P : SeamProfile k) (t : ℝ) :
    P.coeff (t+1) = P.coeff t - (k : ℝ) := by
  have h := P.affine b t
  rw [orientation_b, transverse_b] at h
  push_cast at h
  simpa using h

theorem slope_equivariance {k : ℤ} (P : SeamProfile k) (g : KleinGroup) (t : ℝ) :
    P.slope ((orientation g : ℝ)*t + (transverseCoordinate g : ℝ)) = P.slope t := by
  let e : ℝ := orientation g
  let s : ℝ := transverseCoordinate g
  have he : e*e = 1 := by
    dsimp [e]
    exact_mod_cast orientation_sq g
  have hn : e ≠ 0 := by intro h; rw [h, zero_mul] at he; norm_num at he
  have hd : HasDerivAt (fun z : ℝ => e*z+s) e t := by
    simpa using ((hasDerivAt_id t).const_mul e).add_const s
  have h₁ := (P.deriv (e*t+s)).comp t hd
  have h₂ := ((P.deriv t).const_mul e).sub_const ((k : ℝ)*s)
  have heq : (fun z => P.coeff (e*z+s)) = fun z => e*P.coeff z-(k : ℝ)*s :=
    funext (P.affine g)
  have h := h₁.deriv.symm.trans (congrArg (fun f : ℝ → ℝ => deriv f t) heq)
  have hh : P.slope (e*t+s)*e = e*P.slope t := h.trans h₂.deriv
  apply mul_right_cancel₀ hn
  simpa [mul_comm] using hh

theorem curvature_twisted {k : ℤ} (P : SeamProfile k) (g : KleinGroup) (x u v : Plane) :
    localCurvature P (deckPoint g x) (deckTangent g u) (deckTangent g v) =
      (orientation g : ℝ)*localCurvature P x u v := by
  rw [local_curvature, local_curvature]
  unfold deckPoint deckTangent
  simp only
  rw [slope_equivariance]
  ring

theorem cover_integral_eq {k : ℤ} (P : SeamProfile k) :
    coverIntegral P = (torusPeriod k : ℝ) := by
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => P.deriv t) (P.continuousSlope.intervalIntegrable 0 1)
  unfold coverIntegral
  rw [hf, torusPeriod_eq]
  have h := translation_jump P 0
  norm_num at h
  push_cast
  linarith

/-- The normalized index on the Klein quotient is half of the
oriented-double-cover curvature integral (period-one normalization). -/
def normalizedIndex {k : ℤ} (P : SeamProfile k) : ℝ := coverIntegral P / 2

theorem normalized_index_eq {k : ℤ} (P : SeamProfile k) :
    normalizedIndex P = (k : ℝ) := by
  rw [normalizedIndex, cover_integral_eq, torusPeriod_eq]
  push_cast
  ring

/-- Subtracting even and odd connections gives the relative Berezinian
connection, including the difference of the integer seam labels. -/
def relativeProfile {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l) :
    SeamProfile (k-l) where
  coeff := fun t => P.coeff t - Q.coeff t
  slope := fun t => P.slope t - Q.slope t
  deriv t := (P.deriv t).sub (Q.deriv t)
  continuousSlope := P.continuousSlope.sub Q.continuousSlope
  affine g t := by
    rw [P.affine, Q.affine]
    push_cast
    ring

theorem relative_curvature {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l) (x u v : Plane) :
    localCurvature (relativeProfile P Q) x u v =
      localCurvature P x u v - localCurvature Q x u v := by
  simp only [local_curvature, relativeProfile]
  ring

theorem relative_period {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l) :
    coverIntegral (relativeProfile P Q) = coverIntegral P - coverIntegral Q := by
  rw [cover_integral_eq, cover_integral_eq, cover_integral_eq]
  simp only [torusPeriod_eq]
  push_cast
  ring

theorem integral_index_faithful {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l) :
    coverIntegral P = coverIntegral Q ↔ integralClass k = integralClass l := by
  rw [cover_integral_eq, cover_integral_eq, integralClass_eq_iff,
    torusPeriod_eq, torusPeriod_eq]
  push_cast
  constructor
  · intro h
    exact_mod_cast (show (k : ℝ) = (l : ℝ) by linarith)
  · rintro rfl
    rfl

theorem pin_period_iff {k l : ℤ} (P : SeamProfile k) (Q : SeamProfile l) :
    kleinClass (k : F₂) = kleinClass (l : F₂) ↔
      ∃ n : ℤ, coverIntegral P - coverIntegral Q = 4*(n : ℝ) := by
  rw [quantized_parity, cover_integral_eq, cover_integral_eq]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨n, ?_⟩
    exact_mod_cast hn
  · rintro ⟨n, hn⟩
    have hh : torusPeriod k - torusPeriod l = 4*n := by exact_mod_cast hn
    rw [hh]
    omega

/-- The actual iterated integral of the curvature on the oriented rectangle. -/
theorem cover_integral_surface {k : ℤ} (P : SeamProfile k) :
    (∫ y in (0:ℝ)..2, ∫ x in (0:ℝ)..1,
      localCurvature P (x,y) (0,1) (1,0)) = coverIntegral P := by
  simp only [local_curvature, zero_mul, zero_sub, mul_neg, mul_one]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_neg]
  unfold coverIntegral
  simp [smul_eq_mul]

/-- Reduction of the seam cocycle itself, not just of its degree. -/
theorem seam_mod2_comparison (k : ℤ) (g h : KleinGroup) :
    (seamCocycle k g h : F₂) - cup (k : F₂) g h =
      (seamCorrection k h : F₂) - (seamCorrection k (g*h) : F₂) +
        (seamCorrection k g : F₂) := by
  have hh := congrArg (fun z : ℤ => (z : F₂)) (seam_comparison k g h)
  push_cast at hh
  rwa [lattice_mod2, orientation_mod2, one_mul] at hh

def nativePinSeam (k : ℤ) : cocycles₂ Coeff :=
  ⟨fun p => (seamCocycle k p.1 p.2 : F₂),
    (mem_cocycles₂_iff _).2 (by
      intro g h j
      have hh := congrArg (fun z : ℤ => (z : F₂)) (seam_cocycle_law k g h j)
      push_cast at hh
      rwa [orientation_mod2, one_mul] at hh)⟩

theorem pin_seam_class (k : ℤ) :
    H2π Coeff (nativePinSeam k) = kleinClass (k : F₂) := by
  change H2π Coeff (nativePinSeam k) = H2π Coeff (kleinCocycle (k : F₂))
  rw [H2π_eq_iff]
  refine ⟨fun g => (seamCorrection k g : F₂), ?_⟩
  funext p
  exact (seam_mod2_comparison k p.1 p.2).symm

theorem seam_pin_zero_iff (k : ℤ) :
    H2π Coeff (nativePinSeam k) = 0 ↔ k % 2 = 0 := by
  rw [pin_seam_class, kleinClass_eq_zero_iff]
  constructor
  · intro h
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 h)
  · intro h
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).2 (Int.dvd_of_emod_eq_zero h)

end InfoGeometry.Canonical.KleinCircleConnectionIndex
