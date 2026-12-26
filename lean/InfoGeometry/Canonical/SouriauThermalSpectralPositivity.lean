/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.SouriauModularGibbs
import InfoGeometry.Canonical.SouriauLegendreMomentum
import InfoGeometry.Canonical.SouriauMaurerCartanQuantization
import InfoGeometry.Canonical.GaloisInvariantSpectralMetric

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SouriauThermalSpectralPositivity
open SouriauFiniteGibbsEquivariance SouriauModularGibbs Matrix
open SouriauMaurerCartanQuantization GradedSpectralResolvent
open GaloisInvariantSpectralMetric
open scoped BigOperators ComplexOrder

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
variable {d : ℕ}

/-- The real centered Gibbs score embedded in its complexified spectral space. -/
def scoreMatrix (C : X → ℝ) (A : Fin d → X → ℝ) : Matrix X (Fin d) ℂ :=
  Matrix.of fun x i => ((Real.sqrt (probability C x) * centered C (A i) x : ℝ) : ℂ)

def fisherMatrix (C : X → ℝ) (A : Fin d → X → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  (scoreMatrix C A)ᴴ * scoreMatrix C A

theorem fisher_entry (C : X → ℝ) (A : Fin d → X → ℝ) (i j : Fin d) :
    fisherMatrix C A i j = (covariance C (A i) (A j) : ℝ) := by
  rw [covariance_centered]
  unfold fisherMatrix scoreMatrix expectation
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Complex.ofReal_mul]
  congr 1
  calc (Real.sqrt (probability C x) * centered C (A i) x) *
      (Real.sqrt (probability C x) * centered C (A j) x) =
      (Real.sqrt (probability C x))^2 * (centered C (A i) x * centered C (A j) x) := by ring
    _ = _ := by rw [Real.sq_sqrt (probability_pos C x).le]

/-- Separation of the centered features, independent of the positive Gibbs weights. -/
def separates (C : X → ℝ) (A : Fin d → X → ℝ) : Prop :=
  ∀ v : Fin d → ℂ, (∀ x, ∑ i, (centered C (A i) x : ℂ) * v i = 0) → v = 0

theorem score_injective (C : X → ℝ) (A : Fin d → X → ℝ) (h : separates C A) :
    Function.Injective (scoreMatrix C A).mulVec := by
  intro u v huv
  have hz : (scoreMatrix C A) *ᵥ (u-v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  have hs : ∀ x, ∑ i, (centered C (A i) x : ℂ) * (u-v) i = 0 := by
    intro x
    have hh := congrFun hz x
    simp only [Matrix.mulVec, dotProduct, scoreMatrix, Matrix.of_apply, Pi.zero_apply,
      Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (probability_pos C x)).ne')
  exact sub_eq_zero.mp (h _ hs)

theorem fisher_posDef (C : X → ℝ) (A : Fin d → X → ℝ) (h : separates C A) :
    (fisherMatrix C A).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (score_injective C A h)

/-- The finite thermal metric gives the positive form for a conditional
spectral localization theorem. The zero realization is not constructed. -/
theorem thermal_spectral_localization {q : ℝ} (hq : 1 < q) (C : X → ℝ)
    (A : Fin d → X → ℝ) (h : separates C A)
    (F : Matrix (Fin d) (Fin d) ℂ)
    (hF : Fᴴ * fisherMatrix C A * F = (q : ℂ) • fisherMatrix C A)
    (L : ℂ → ℂ) (nontrivial : ℂ → Prop)
    (realization : ∀ s, L s = 0 → nontrivial s →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    ∀ s, L s = 0 → nontrivial s → s.re = 1/2 :=
  spectral_RH_of_positive_metric hq L nontrivial _ F (fisher_posDef C A h) hF realization

section ThermodynamicMomentum
open SouriauLegendreMomentum
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem momentum_ray_derivative (J : X → V →ₗ[ℝ] ℝ) (β u v : V) :
    HasDerivAt (fun t : ℝ => meanMomentum J (β+t • u) v)
      (-covariance (cost J β) (fun x => J x u) (fun x => J x v)) 0 := by
  convert expectation_ray_derivative (cost J β) (fun x => J x u)
    (fun x => J x v) using 1
  funext t
  rw [meanMomentum_apply]
  congr 1
  funext x
  simp [cost, costRay, map_add, map_smul, smul_eq_mul]

theorem centered_affine_transport (C D A B : X → ℝ) (e : Equiv.Perm X) (c a : ℝ)
    (hc : ∀ x, D (e x) = C x+c) (ha : ∀ x, B (e x) = A x+a) (x : X) :
    centered D B (e x) = centered C A x := by
  unfold centered
  rw [ha, expectation_transport C D (fun y => A y+a) B e c hc ha, expectation_add_const]
  ring

theorem affine_fisher_isometry (J J' : X → V →ₗ[ℝ] ℝ) (L : V ≃ₗ[ℝ] V)
    (c : V →ₗ[ℝ] ℝ) (e : Equiv.Perm X)
    (h : ∀ x, J' (e x) = (J x).comp L.symm.toLinearMap + c) (β u v : V) :
    covariance (cost J' (L β)) (fun x => J' x (L u)) (fun x => J' x (L v)) =
      covariance (cost J β) (fun x => J x u) (fun x => J x v) := by
  have hh (w : V) (x : X) : J' (e x) (L w) = J x w + c (L w) := by simp [h x]
  have hc : ∀ x, cost J' (L β) (e x) = cost J β x + c (L β) := hh β
  rw [covariance_centered, covariance_centered]
  apply expectation_transport _ _ _ _ e (c (L β)) hc
  intro x
  rw [centered_affine_transport _ _ _ _ e (c (L β)) (c (L u)) hc (hh u) x,
      centered_affine_transport _ _ _ _ e (c (L β)) (c (L v)) hc (hh v) x]

end ThermodynamicMomentum

section Determinant
variable [DecidableEq X] [DecidableEq Y]

theorem log_density_determinant (C : X → ℝ) :
    Real.log (densityMatrix C).det = -(modularMatrix C).trace := by
  rw [densityMatrix, Matrix.det_diagonal, Real.log_prod (fun x _ => (probability_pos C x).ne')]
  simp [modularMatrix, modularEnergy]

/-- This is an unweighted graded trace, not the normalized thermal entropy. -/
theorem log_graded_density_ber (C : X → ℝ) (D : Y → ℝ) :
    Real.log (frameBer (densityMatrix C) (densityMatrix D)) =
      -supertrace (modularMatrix C) (modularMatrix D) := by
  unfold frameBer supertrace
  rw [Real.log_div (density_det_pos C).ne' (density_det_pos D).ne',
    log_density_determinant C, log_density_determinant D]
  ring

theorem density_det_transport (C D : X → ℝ) (e : Equiv.Perm X) (c : ℝ)
    (h : ∀ x, D (e x) = C x+c) :
    (densityMatrix D).det = (densityMatrix C).det := by
  simp only [densityMatrix, Matrix.det_diagonal]
  rw [← Equiv.prod_comp e (probability D)]
  exact Finset.prod_congr rfl fun x _ => probability_transport C D e c h x

open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent

variable {B : Type*} [MulAction KleinGroup B]

/-- Genuine orbit quotient scalar of normalized graded Gibbs determinants.
The state relabeling and affine energy shift are supplied for each group element. -/
def descendedThermalBer (C : B → X → ℝ) (D : B → Y → ℝ)
    (e : KleinGroup → Equiv.Perm X) (f : KleinGroup → Equiv.Perm Y)
    (a b : KleinGroup → B → ℝ)
    (hC : ∀ g z x, C (g • z) (e g x) = C z x + a g z)
    (hD : ∀ g z y, D (g • z) (f g y) = D z y + b g z) :
    StrictFactor.BaseQuot (X := B) → ℝ :=
  Quotient.lift (fun z => frameBer (densityMatrix (C z)) (densityMatrix (D z))) (by
    intro z w h
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
    rw [← hg]
    unfold frameBer
    rw [density_det_transport (C w) (C (g • w)) (e g) (a g w) (hC g w),
      density_det_transport (D w) (D (g • w)) (f g) (b g w) (hD g w)])

theorem descendedThermalBer_pos (C : B → X → ℝ) (D : B → Y → ℝ)
    (e : KleinGroup → Equiv.Perm X) (f : KleinGroup → Equiv.Perm Y)
    (a b : KleinGroup → B → ℝ)
    (hC : ∀ g z x, C (g • z) (e g x) = C z x + a g z)
    (hD : ∀ g z y, D (g • z) (f g y) = D z y + b g z)
    (q : StrictFactor.BaseQuot (X := B)) :
    0 < descendedThermalBer C D e f a b hC hD q := by
  refine Quotient.inductionOn q fun z => ?_
  exact div_pos (density_det_pos (C z)) (density_det_pos (D z))

end Determinant
end InfoGeometry.Canonical.SouriauThermalSpectralPositivity
