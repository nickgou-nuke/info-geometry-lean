/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Canonical.FiniteTomitaKuboMori
import InfoGeometry.Canonical.SouriauLegendreMomentum

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularParaKahlerHessian
open FiniteTomitaKuboMori FaithfulModularDrazin
open SouriauModularGibbs SouriauFiniteGibbsEquivariance
open SouriauLegendreMomentum Matrix
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

/-- BKM in the faithful density eigenframe, as a native bilinear form. -/
def bkmForm (p : n → ℝ) : LinearMap.BilinForm ℝ Mat where
  toFun X :=
    { toFun := fun Y => kuboPair p X Y
      map_add' := by
        intro Y Z
        simp only [kuboPair, hsPair, kuboAction, Matrix.of_apply,
          Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a Y
        simp only [kuboPair, hsPair, kuboAction, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij _
        simp [mul_assoc, mul_comm, mul_left_comm] }
  map_add' X Z := by
    apply LinearMap.ext
    intro Y
    change kuboPair p (X+Z) Y = kuboPair p X Y+kuboPair p Z Y
    simp only [kuboPair, hsPair, kuboAction,
      Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a X := by
    apply LinearMap.ext
    intro Y
    change kuboPair p (a • X) Y = a*kuboPair p X Y
    simp only [kuboPair, hsPair, kuboAction,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    noncomm_ring

theorem bkmForm_apply (p : n → ℝ) (X Y : Mat) :
    bkmForm p X Y = kuboPair p X Y := rfl

theorem bkmForm_symm (p : n → ℝ) (X Y : Mat) :
    bkmForm p X Y = bkmForm p Y X := kubo_pair_symm p X Y

theorem bkmForm_pos (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Mat) (hX : X ≠ 0) :
    0 < bkmForm p X X := kubo_pair_positive p hp X hX

theorem bkmForm_nonneg (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Mat) :
    0 ≤ bkmForm p X X := by
  by_cases h : X=0
  · simp [h]
  · exact (bkmForm_pos p hp X h).le

theorem bkmForm_zero_iff (p : n → ℝ) (hp : ∀ i, 0 < p i) (X : Mat) :
    bkmForm p X X=0 ↔ X=0 := by
  constructor
  · intro h
    by_contra hn
    exact (ne_of_gt (bkmForm_pos p hp X hn)) h
  · rintro rfl
    simp

/-- Metric square polarization, with no skew form inferred from a Hessian. -/
theorem bkm_polarization (p : n → ℝ) (X Y : Mat) :
    bkmForm p (X+Y) (X+Y)-bkmForm p X X-bkmForm p Y Y =
      2*bkmForm p X Y := by
  simp only [map_add, LinearMap.add_apply]
  rw [bkmForm_symm p Y X]
  ring

/-- The linear Legendre graph is Lagrangian in finite dimension by the
standard dimension argument; here we certify isotropy and the metric pullback. -/
theorem bkm_legendre_graph (p : n → ℝ) (X Y : Mat) :
    symplectic (X,bkmForm p X) (Y,bkmForm p Y)=0 ∧
    neutralMetric (X,bkmForm p X) (Y,bkmForm p Y)=2*bkmForm p X Y :=
  legendre_graph (bkmForm p) (bkmForm_symm p) X Y

/-- Exact, analytic second derivative on the commuting finite Gibbs ray.
No noncommutative Frechet differentiability theorem is presumed. -/
theorem gibbs_hessian_graph [Nonempty n] (C A : n → ℝ) :
    let X := diagonal (centered C A)
    neutralMetric (X,bkmForm (probability C) X) (X,bkmForm (probability C) X) =
      2*deriv (deriv (fun s : ℝ => Real.log (partition (costRay C A s)))) 0 := by
  dsimp only
  rw [(bkm_legendre_graph (probability C) _ _).2,
    kubo_gibbs_massieu_hessian]
  <;> rfl

/-- Actual Hessian form and the mode-space Kubo matrix have the same readout. -/
theorem bkm_mode_readout (p : n → ℝ) (X Y : Mat) :
    bkmForm p X Y = dotProduct (flatten X) (kuboMatrix p *ᵥ flatten Y) := by
  rw [← kubo_flatten p Y]
  rfl

/-- The full metric factor retains the modular centralizer response. -/
theorem bkm_modular_factor (p : n → ℝ) :
    kuboMatrix p = rightWeight p *
      ((generatorDrazin p).inverse*(delta p-1)+(generatorDrazin p).radical) :=
  kubo_drazin_correspondence p

section Frechet
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Analytic adapter for a native second Frechet derivative. The supplied
identification is exactly the missing noncommuting analytic obligation;
the theorem transfers symmetry and positivity without assuming either. -/
theorem frechet_hessian_bkm (p : n → ℝ) (hp : ∀ i, 0 < p i)
    (Ψ : V → ℝ) (z : V) (S : V →ₗ[ℝ] Mat)
    (L : V →L[ℝ] (V →L[ℝ] ℝ))
    (hL : HasFDerivAt (fderiv ℝ Ψ) L z)
    (hB : ∀ u v, L u v=bkmForm p (S u) (S v)) (u v : V) :
    fderiv ℝ (fderiv ℝ Ψ) z u v=bkmForm p (S u) (S v) ∧
    fderiv ℝ (fderiv ℝ Ψ) z u v=fderiv ℝ (fderiv ℝ Ψ) z v u ∧
    0 ≤ fderiv ℝ (fderiv ℝ Ψ) z u u := by
  rw [hL.fderiv]
  exact ⟨hB u v, by rw [hB,hB,bkmForm_symm p (S u) (S v)],
    by rw [hB]; exact bkmForm_nonneg p hp (S u)⟩

end Frechet
end InfoGeometry.Canonical.ModularParaKahlerHessian
end
