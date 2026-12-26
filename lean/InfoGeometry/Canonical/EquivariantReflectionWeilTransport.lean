/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ReflectionWeilPolarization
import InfoGeometry.Physics.KleinPinPolarizedWeilDescent

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ReflectionWeilPolarization
open InfoGeometry.Physics.GeneralizedWeilBilinear

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Metric-preserving reflection intertwiners transport both parts of the
Weil form. This is the adjoint level, independent of the line multiplier. -/
theorem symmetric_transport (G : Form V) (H : Form W)
    (T : V →ₗ[ℝ] V) (U : W →ₗ[ℝ] W) (L : V →ₗ[ℝ] W)
    (hG : ∀ x y, H (L x) (L y)=G x y)
    (hT : ∀ x,U (L x)=L (T x)) (x y : V) :
    symmetric H U (L x) (L y)=symmetric G T x y := by
  simp only [symmetric_apply,hT,hG]

theorem skew_transport (G : Form V) (H : Form W)
    (T : V →ₗ[ℝ] V) (U : W →ₗ[ℝ] W) (L : V →ₗ[ℝ] W)
    (hG : ∀ x y,H (L x) (L y)=G x y)
    (hT : ∀ x,U (L x)=L (T x)) (x y : V) :
    skew H U (L x) (L y)=skew G T x y := by
  simp only [skew_apply,hT,hG]

/-- An orientation-reversing intertwiner changes the sign, rather than
giving an invariant scalar. It calls for an orientation local system. -/
theorem symmetric_anti_transport (G : Form V) (H : Form W)
    (T : V →ₗ[ℝ] V) (U : W →ₗ[ℝ] W) (L : V →ₗ[ℝ] W)
    (hG : ∀ x y,H (L x) (L y)=G x y)
    (hT : ∀ x,U (L x)= -L (T x)) (x y : V) :
    symmetric H U (L x) (L y)= -symmetric G T x y := by
  simp only [symmetric_apply,hT,map_neg,hG]
  ring

theorem skew_anti_transport (G : Form V) (H : Form W)
    (T : V →ₗ[ℝ] V) (U : W →ₗ[ℝ] W) (L : V →ₗ[ℝ] W)
    (hG : ∀ x y,H (L x) (L y)=G x y)
    (hT : ∀ x,U (L x)= -L (T x)) (x y : V) :
    skew H U (L x) (L y)= -skew G T x y := by
  simp only [skew_apply,hT,map_neg,hG]
  ring

theorem central_sign_symmetric (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    symmetric G T (-x) (-y)=symmetric G T x y := by
  simp

theorem central_sign_skew (G : Form V) (T : V →ₗ[ℝ] V) (x y : V) :
    skew G T (-x) (-y)=skew G T x y := by
  simp

/-- Descend actual scalar evaluations once the base equivalence is certified
to preserve the metric and reflection. No claim of line-bundle descent. -/
def descendedSymmetric {X : Type*} (r : Setoid X)
    (G : X → Form V) (T : X → V →ₗ[ℝ] V)
    (h : ∀ a b, r.r a b → ∀ x y,
      symmetric (G a) (T a) x y=symmetric (G b) (T b) x y)
    (x y : V) : Quotient r → ℝ :=
  Quotient.lift (fun a => symmetric (G a) (T a) x y)
    (fun a b hab => h a b hab x y)

theorem descendedSymmetric_mk {X : Type*} (r : Setoid X)
    (G : X → Form V) (T : X → V →ₗ[ℝ] V)
    (h : ∀ a b, r.r a b → ∀ x y,
      symmetric (G a) (T a) x y=symmetric (G b) (T b) x y)
    (x y : V) (a : X) :
    descendedSymmetric r G T h x y (Quotient.mk r a)=symmetric (G a) (T a) x y := rfl

end InfoGeometry.Canonical.ReflectionWeilPolarization
