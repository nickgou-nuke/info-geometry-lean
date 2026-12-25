/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.PrimeLegendreBerezinianCurvature
import InfoGeometry.Canonical.KleinIntegralLatticeQuantization
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
namespace InfoGeometry.Canonical.PrimeKleinCurvatureForms

open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Topology.KleinQuotientDeckInvariants

abbrev Plane := ℝ × ℝ

/-- A concrete local real-line connection in the mixed affine chart:
A = (d/dt log Ber H(t)) dy. -/
def connectionForm (P Q : PrimeFamily) (x : Plane) : Plane →L[ℝ] ℝ :=
  berConnection P Q x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Alternation of real Fréchet derivatives of the 1-form's coefficients.
This is the coordinate exterior derivative, not a separately postulated F. -/
def curvatureForm (P Q : PrimeFamily) (x u v : Plane) : ℝ :=
  fderiv ℝ (fun z => connectionForm P Q z v) x u -
  fderiv ℝ (fun z => connectionForm P Q z u) x v

theorem connectionForm_derivative (P Q : PrimeFamily) (x v : Plane) :
    HasFDerivAt (fun z => connectionForm P Q z v)
      ((berCurvature P Q x.1 * v.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
  exact ((ber_curvature P Q x.1).mul_const v.2).comp_hasFDerivAt x
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt

theorem curvature_form_comparison (P Q : PrimeFamily) (x u v : Plane) :
    curvatureForm P Q x u v =
      berCurvature P Q x.1 * (u.1*v.2-u.2*v.1) := by
  unfold curvatureForm
  rw [(connectionForm_derivative P Q x v).fderiv,
    (connectionForm_derivative P Q x u).fderiv]
  change (berCurvature P Q x.1 * v.2) * u.1 -
    (berCurvature P Q x.1 * u.2) * v.1 =
      berCurvature P Q x.1 * (u.1*v.2-u.2*v.1)
  ring

/-- Actual native alternating 2-form for the coordinate curvature. -/
def curvatureAlternating (P Q : PrimeFamily) (x : Plane) :
    (Fin 2 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  berCurvature P Q x.1 • Matrix.detRowAlternating

theorem alternating_comparison (P Q : PrimeFamily) (x : Plane)
    (v : Matrix (Fin 2) (Fin 2) ℝ) :
    curvatureAlternating P Q x v =
      curvatureForm P Q x (v 0 0, v 0 1) (v 1 0, v 1 1) := by
  rw [curvature_form_comparison]
  change berCurvature P Q x.1 * Matrix.det v =
    berCurvature P Q x.1 * (v 0 0 * v 1 1 - v 0 1 * v 1 0)
  rw [Matrix.det_fin_two]

/-- Affine deck action read from the existing integer lattice coordinates. -/
def deckPoint (g : KleinGroup) (x : Plane) : Plane :=
  ((orientation g : ℝ) * x.1 + (transverseCoordinate g : ℝ),
    x.2 + (glideCoordinate g : ℝ))

def deckTangent (g : KleinGroup) (u : Plane) : Plane :=
  ((orientation g : ℝ) * u.1, u.2)

theorem deckPoint_mul (g h : KleinGroup) (x : Plane) :
    deckPoint (g*h) x = deckPoint g (deckPoint h x) := by
  unfold deckPoint
  rw [orientation_mul, transverse_mul, glide_mul]
  push_cast
  apply Prod.ext <;> ring

/-- Twisted descent is exactly scalar invariance. Ordinary 2-form descent
instead requires the orientation sign in the scalar coefficient. -/
theorem twisted_equivariance_iff (P Q : PrimeFamily) (g : KleinGroup) (x : Plane) :
    (∀ u v : Plane,
      curvatureForm P Q (deckPoint g x) (deckTangent g u) (deckTangent g v) =
        (orientation g : ℝ) * curvatureForm P Q x u v) ↔
      berCurvature P Q (deckPoint g x).1 = berCurvature P Q x.1 := by
  constructor
  · intro h
    have hh := h (1,0) (0,1)
    rw [curvature_form_comparison, curvature_form_comparison] at hh
    change berCurvature P Q (deckPoint g x).1 *
      ((orientation g : ℝ) * 1 * 1 - 0 * ((orientation g : ℝ)*0)) =
      (orientation g : ℝ) * (berCurvature P Q x.1 * (1*1-0*0)) at hh
    have hn : (orientation g : ℝ) ≠ 0 := by
      have hsq : (orientation g : ℝ) * (orientation g : ℝ) = 1 := by
        exact_mod_cast orientation_sq g
      intro hz
      rw [hz, zero_mul] at hsq
      exact zero_ne_one hsq
    apply mul_right_cancel₀ hn
    linarith
  · intro h u v
    rw [curvature_form_comparison, curvature_form_comparison, h]
    unfold deckTangent
    ring

theorem ordinary_equivariance_iff (P Q : PrimeFamily) (g : KleinGroup) (x : Plane) :
    (∀ u v : Plane,
      curvatureForm P Q (deckPoint g x) (deckTangent g u) (deckTangent g v) =
        curvatureForm P Q x u v) ↔
      berCurvature P Q (deckPoint g x).1 =
        (orientation g : ℝ) * berCurvature P Q x.1 := by
  have hs : (orientation g : ℝ) * (orientation g : ℝ) = 1 := by
    exact_mod_cast orientation_sq g
  constructor
  · intro h
    have hh := h (1,0) (0,1)
    rw [curvature_form_comparison, curvature_form_comparison] at hh
    change berCurvature P Q (deckPoint g x).1 *
      ((orientation g : ℝ) * 1 * 1 - 0 * ((orientation g : ℝ)*0)) =
      berCurvature P Q x.1 * (1*1-0*0) at hh
    linear_combination (orientation g : ℝ) * hh -
      berCurvature P Q (deckPoint g x).1 * hs
  · intro h u v
    rw [curvature_form_comparison, curvature_form_comparison, h]
    unfold deckTangent
    linear_combination (berCurvature P Q x.1 * (u.1*v.2-u.2*v.1)) * hs

theorem deckPoint_glide_fst (x : Plane) : (deckPoint a x).1 = -x.1 := by
  unfold deckPoint orientation
  rw [glide_a, transverse_a]
  norm_num [signZ]

theorem glide_twisted_of_even (P Q : PrimeFamily)
    (he : ∀ t, berCurvature P Q (-t) = berCurvature P Q t) (x : Plane) :
    ∀ u v : Plane,
      curvatureForm P Q (deckPoint a x) (deckTangent a u) (deckTangent a v) =
        (orientation a : ℝ) * curvatureForm P Q x u v := by
  apply (twisted_equivariance_iff P Q a x).2
  rw [deckPoint_glide_fst, he]

/-- Rectangular boundary period of this explicit 1-form. The horizontal
legs vanish, the vertical legs give exactly this difference. -/
def boundaryFlux (P Q : PrimeFamily) (lo hi width : ℝ) : ℝ :=
  width * (berConnection P Q hi - berConnection P Q lo)

theorem boundaryFlux_derivative (P Q : PrimeFamily) (lo hi width : ℝ) :
    HasDerivAt (fun t => boundaryFlux P Q lo t width)
      (width * berCurvature P Q hi) hi :=
  ((ber_curvature P Q hi).sub_const (berConnection P Q lo)).const_mul width

/-- Explicit period matching is a hypothesis, never inferred from the
arithmetic potential. This is a lattice quantization compatibility criterion. -/
theorem quantized_boundary_compatibility (P Q : PrimeFamily)
    (lo hi width unit : ℝ) (hu : unit ≠ 0) (k l : ℤ)
    (hperiod : boundaryFlux P Q lo hi width = unit * ((torusPeriod k - torusPeriod l : ℤ) : ℝ)) :
    kleinClass (k : F₂) = kleinClass (l : F₂) ↔
      ∃ n : ℤ, boundaryFlux P Q lo hi width = unit * (4 * (n : ℝ)) := by
  rw [quantized_parity]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨n, ?_⟩
    rw [hperiod, hn, Int.cast_mul]
    norm_num
  · rintro ⟨n, hn⟩
    rw [hperiod] at hn
    have hh := mul_left_cancel₀ hu hn
    have hz : torusPeriod k - torusPeriod l = 4*n := by
      exact_mod_cast hh
    rw [hz]
    omega

end InfoGeometry.Canonical.PrimeKleinCurvatureForms
