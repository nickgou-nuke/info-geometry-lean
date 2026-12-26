/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.WeylBerezinianCharacter
import InfoGeometry.Canonical.SouriauModularGibbs
import InfoGeometry.Canonical.PrimeSouriauThermodynamics
import InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge

/-!
# Souriau Weyl Arithmetic Gibbs Bridge

Bridges finite Gibbs central-shift invariance, logarithmic cooling entropy derivatives,
prime cavity Gibbs-Duhem identities, and chiral Drazin Weyl characters.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge
open InfoGeometry.Canonical
open SouriauFiniteGibbsEquivariance SouriauModularGibbs
open scoped BigOperators

variable {X : Type*} [Fintype X] [Nonempty X]

theorem gibbs_central_shift (C : X → ℝ) (c : ℝ) (x : X) :
    probability (fun y => C y+c) x=probability C x := by
  simpa using probability_transport C (fun y => C y+c) (Equiv.refl X) c
    (fun _ => rfl) x

theorem modular_central_shift (C : X → ℝ) (c : ℝ) (x : X) :
    modularEnergy (fun y => C y+c) x=modularEnergy C x := by
  unfold modularEnergy
  rw [gibbs_central_shift]

theorem entropy_central_shift (C : X → ℝ) (c : ℝ) :
    entropy (fun y => C y+c)=entropy C :=
  entropy_transport C (fun y => C y+c) (Equiv.refl X) c (fun _ => rfl)

/-- C+t C is the first-order logarithmic cooling direction. For fixed
C=βH, its normalized state derivative is minus the entropy-gradient ray. -/
theorem cooling_entropy_derivative (C : X → ℝ) :
    HasDerivAt (fun t : ℝ => entropy (costRay C C t)) (-covariance C C C) 0 := by
  have he (t : ℝ) : entropy (costRay C C t) =
      Real.log (partition (costRay C C t)) +
        (expectation (costRay C C t) C+t*expectation (costRay C C t) C) := by
    unfold entropy
    congr 1
    unfold expectation
    simp only [costRay,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    ring
  have h := (massieu_ray_derivative C C).add
    ((expectation_ray_derivative C C C).add
      ((hasDerivAt_id (0:ℝ)).mul (expectation_ray_derivative C C C)))
  have hz : costRay C C 0=C := by funext x; simp [costRay]
  convert h using 1
  · funext t
    exact he t
  · simp [hz]

theorem cooling_entropy_nonpositive (C : X → ℝ) :
    deriv (fun t : ℝ => entropy (costRay C C t)) 0 ≤ 0 := by
  rw [(cooling_entropy_derivative C).deriv]
  exact neg_nonpos.mpr (covariance_positive C C)

theorem cooling_entropy_strict (C : X → ℝ) (x : X)
    (hx : centered C C x≠0) :
    deriv (fun t : ℝ => entropy (costRay C C t)) 0 < 0 := by
  rw [(cooling_entropy_derivative C).deriv]
  exact neg_neg_of_pos (covariance_strict_pos C C x hx)

open PrimeSouriauThermodynamics PrimeCavityEnsembleLegendre

/-- In a fixed prime Gibbs ensemble the Gibbs–Duhem expression vanishes
on the thermal equilibrium curve; it is not automatically a Weyl field. -/
theorem prime_gibbs_duhem_zero (P : CavityEnsemble) (beta : ℝ) (h : 0 < beta) :
    deriv P.potential beta + CavityThermo.energy P beta=0 := by
  rw [(P.potential_derivative h).deriv]
  unfold CavityThermo.energy
  ring

theorem prime_entropy_log_temperature (P : CavityEnsemble) (beta : ℝ) (h : 0 < beta) :
    HasDerivAt (fun t : ℝ => CavityThermo.entropy P (beta*Real.exp t))
      (-(beta^2*P.hessian beta)) 0 := by
  have ht := (Real.hasDerivAt_exp (0:ℝ)).const_mul beta
  have hi : beta * Real.exp 0 = beta := by simp
  have hh := (CavityThermo.entropy_derivative P h).comp_of_eq 0 ht hi.symm
  exact hh.congr_deriv (by simp only [Real.exp_zero, mul_one]; ring)

/-- Trace localization of the scalar Weyl character in the chiral
Drazin model. This uses the established McKean–Singer identity. -/
theorem chiral_radical_weyl_character
    {n : Type*} [Fintype n] [DecidableEq n]
    (T : InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge.ChiralHodgeDrazinTriple n)
    (w : ℝ) :
    Real.exp (w*T.Γ.trace)=Real.exp (w*(T.Γ*T.Q).trace) := by
  rw [T.index_localization]

end InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge

end
