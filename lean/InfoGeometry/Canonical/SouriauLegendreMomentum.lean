/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.SouriauFiniteGibbsEquivariance
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauLegendreMomentum
open SouriauFiniteGibbsEquivariance
open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Phase (V : Type*) [AddCommGroup V] [Module ℝ V] := V × (V →ₗ[ℝ] ℝ)

def symplectic (x y : Phase V) : ℝ := y.2 x.1 - x.2 y.1
def neutralMetric (x y : Phase V) : ℝ := y.2 x.1 + x.2 y.1

def cotangent (L : V ≃ₗ[ℝ] V) (x : Phase V) : Phase V :=
  (L x.1, x.2.comp L.symm.toLinearMap)

def affineCotangent (L : V ≃ₗ[ℝ] V) (c : V →ₗ[ℝ] ℝ) (x : Phase V) : Phase V :=
  (L x.1, x.2.comp L.symm.toLinearMap + c)

theorem cotangent_symplectic (L : V ≃ₗ[ℝ] V) (x y : Phase V) :
    symplectic (cotangent L x) (cotangent L y) = symplectic x y := by
  simp [symplectic, cotangent]

theorem cotangent_isometry (L : V ≃ₗ[ℝ] V) (x y : Phase V) :
    neutralMetric (cotangent L x) (cotangent L y) = neutralMetric x y := by
  simp [neutralMetric, cotangent]

theorem affine_tangent_map (L : V ≃ₗ[ℝ] V) (c : V →ₗ[ℝ] ℝ) (x v : Phase V) :
    affineCotangent L c (x+v) - affineCotangent L c x = cotangent L v := by
  ext
  · simp [affineCotangent, cotangent, map_add]
  · simp [affineCotangent, cotangent, LinearMap.add_comp]

def momentum (A : V →ₗ[ℝ] V) (x : Phase V) : ℝ := x.2 (A x.1)
def field (A : V →ₗ[ℝ] V) (x : Phase V) : Phase V := (A x.1, -(x.2.comp A))
def momentumDifferential (A : V →ₗ[ℝ] V) (x v : Phase V) : ℝ :=
  v.2 (A x.1) + x.2 (A v.1)

theorem hamiltonian_field (A : V →ₗ[ℝ] V) (x v : Phase V) :
    symplectic (field A x) v = momentumDifferential A x v := by
  simp [symplectic, field, momentumDifferential]

/-- Both infinitesimal tensor invariances hold, not merely the symplectic one. -/
theorem infinitesimal_symplectic (A : V →ₗ[ℝ] V) (x y : Phase V) :
    symplectic (field A x) y + symplectic x (field A y) = 0 := by
  simp [symplectic, field]

theorem infinitesimal_killing (A : V →ₗ[ℝ] V) (x y : Phase V) :
    neutralMetric (field A x) y + neutralMetric x (field A y) = 0 := by
  simp [neutralMetric, field]
  ring

theorem momentum_bracket (A B : V →ₗ[ℝ] V) (x : Phase V) :
    momentumDifferential A x (field B x) = momentum (A.comp B - B.comp A) x := by
  simp [momentumDifferential, field, momentum, map_sub]
  ring

/-- Symmetric linear Hessian graph is isotropic; induced neutral metric is twice Hessian. -/
theorem legendre_graph (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hs : ∀ u v, H u v = H v u) (u v : V) :
    symplectic (u,H u) (v,H v) = 0 ∧
    neutralMetric (u,H u) (v,H v) = 2 * H u v := by
  simp [symplectic, neutralMetric, hs v u]
  ring

section Gibbs
variable {X : Type*} [Fintype X] [Nonempty X]
def cost (J : X → V →ₗ[ℝ] ℝ) (β : V) (x : X) : ℝ := J x β
def meanMomentum (J : X → V →ₗ[ℝ] ℝ) (β : V) : V →ₗ[ℝ] ℝ :=
  ∑ x, probability (cost J β) x • J x

theorem meanMomentum_apply (J : X → V →ₗ[ℝ] ℝ) (β v : V) :
    meanMomentum J β v = expectation (cost J β) (fun x => J x v) := by
  simp [meanMomentum, expectation]

theorem meanMomentum_affine (J J' : X → V →ₗ[ℝ] ℝ) (L : V ≃ₗ[ℝ] V)
    (c : V →ₗ[ℝ] ℝ) (e : Equiv.Perm X)
    (h : ∀ x, J' (e x) = (J x).comp L.symm.toLinearMap + c) (β : V) :
    meanMomentum J' (L β) = (meanMomentum J β).comp L.symm.toLinearMap + c := by
  have hc : ∀ x, cost J' (L β) (e x) = cost J β x + c (L β) := by
    intro x
    simp [cost, h x]
  ext v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [meanMomentum_apply, meanMomentum_apply]
  rw [expectation_transport (cost J β) (cost J' (L β))
    (fun x => J x (L.symm v) + c v) (fun x => J' x v) e (c (L β)) hc]
  · exact expectation_add_const _ _ _
  · intro x
    simp [h x]

end Gibbs
end InfoGeometry.Canonical.SouriauLegendreMomentum
