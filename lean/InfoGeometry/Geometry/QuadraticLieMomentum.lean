/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauContragredientPairing
import InfoGeometry.Canonical.SouriauKKSForm
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Trace

/-!
# Quadratic momentum and the normalization of the Lie bracket

A symplectic intertwiner gives covariance. Infinitesimal skew-adjointness
gives the Hamiltonian differential and the pullback of the algebraic KKS
pairing. The two arguments use different hypotheses. Our convention is
`dH(v) = ω(X_H, v)`. The algebraic identities also hold for degenerate forms.
-/

noncomputable section

namespace InfoGeometry.Geometry.QuadraticLieMomentum

open InfoGeometry.Canonical.SouriauContragredientPairing
open SouriauKKS

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

section Algebra

variable {S : Type*} [AddCommGroup S] [Module ℝ S]
variable (ω : LinearMap.BilinForm ℝ S) (ρ : L →ₗ⁅ℝ⁆ Module.End ℝ S)

/-- The generator is in the first slot. -/
def moment (ψ : S) : Module.Dual ℝ L where
  toFun X := (1 / 2 : ℝ) * ω (ρ X ψ) ψ
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp [mul_left_comm]

@[simp] theorem moment_apply (ψ : S) (X : L) :
    moment ω ρ ψ X = (1 / 2 : ℝ) * ω (ρ X ψ) ψ := rfl

theorem moment_smul (c : ℝ) (ψ : S) :
    moment ω ρ (c • ψ) = (c ^ 2) • moment ω ρ ψ := by
  ext X
  simp only [moment_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

@[simp] theorem moment_neg (ψ : S) : moment ω ρ (-ψ) = moment ω ρ ψ := by
  ext X
  simp

/-- A symmetry on spinors and its compatible action on generators suffice. -/
theorem moment_equivariant (T : S ≃ₗ[ℝ] S) (A : L ≃ₗ[ℝ] L)
    (hT : ∀ u v, ω (T u) (T v) = ω u v)
    (hA : ∀ X v, ρ (A X) (T v) = T (ρ X v)) (ψ : S) :
    moment ω ρ (T ψ) = contragredient A (moment ω ρ ψ) := by
  apply LinearMap.ext
  intro Y
  obtain ⟨X, rfl⟩ := A.surjective Y
  rw [contragredient_pairing_invariant, moment_apply, hA, hT, moment_apply]

/-- This covariance test does not determine the scale. -/
theorem scaled_equivariant (T : S ≃ₗ[ℝ] S) (A : L ≃ₗ[ℝ] L)
    (hT : ∀ u v, ω (T u) (T v) = ω u v)
    (hA : ∀ X v, ρ (A X) (T v) = T (ρ X v)) (c : ℝ) (ψ : S) :
    c • moment ω ρ (T ψ) = contragredient A (c • moment ω ρ ψ) := by
  rw [moment_equivariant ω ρ T A hT hA, map_smul]

variable {ω ρ}

theorem pairing_swap (hω : ω.IsAlt) {D : Module.End ℝ S}
    (hD : ω.IsSkewAdjoint D) (x y : S) : ω (D x) y = ω (D y) x := by
  rw [show ω (D x) y = ω x (-(D y)) from hD x y, map_neg, hω.neg_eq]

/-- The Lie–Poisson identity on linear observables, with its normalization. -/
theorem pullback_kks (hω : ω.IsAlt) (hρ : ∀ X, ω.IsSkewAdjoint (ρ X))
    (ψ : S) (X Y : L) :
    ω (ρ X ψ) (ρ Y ψ) = kksForm (moment ω ρ ψ) X Y := by
  rw [kksForm, moment_apply, LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, map_sub, LinearMap.sub_apply,
    pairing_swap hω (hρ X) (ρ Y ψ) ψ, pairing_swap hω (hρ Y) (ρ X ψ) ψ,
    ← hω.neg_eq (ρ X ψ) (ρ Y ψ)]
  ring

/-- The defect of the bracket identity for the rescaled Hamiltonians.
Their vector fields scale by the same factor as the functions. -/
theorem scale_defect (hω : ω.IsAlt) (hρ : ∀ X, ω.IsSkewAdjoint (ρ X))
    (ψ : S) (X Y : L) (c : ℝ) :
    ω (c • ρ X ψ) (c • ρ Y ψ) - kksForm (c • moment ω ρ ψ) X Y =
      (c ^ 2 - c) * kksForm (moment ω ρ ψ) X Y := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pullback_kks hω hρ]
  simp only [kksForm, LinearMap.smul_apply, smul_eq_mul]
  ring

end Algebra

section Dynamics

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable {ω : LinearMap.BilinForm ℝ S} {ρ : L →ₗ⁅ℝ⁆ Module.End ℝ S}

/-- Differentiate along an arbitrary differentiable curve of spinors. -/
theorem hasDerivAt_moment (hω : ω.IsAlt) (X : L) (hX : ω.IsSkewAdjoint (ρ X))
    {ψ : ℝ → S} {v : S} {t : ℝ} (hψ : HasDerivAt ψ v t) :
    HasDerivAt (fun s => moment ω ρ (ψ s) X) (ω (ρ X (ψ t)) v) t := by
  let B := (LinearMap.comp ω (ρ X)).toContinuousBilinearMap
  have h := (ContinuousLinearMap.hasDerivAt_of_bilinear (B := B)
    (fun _ => hψ) (fun _ => hψ)).const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s => moment ω ρ (ψ s) X)
    ((1 / 2 : ℝ) * (ω (ρ X (ψ t)) v + ω (ρ X v) (ψ t))) t at h
  rw [pairing_swap hω hX v (ψ t), ← two_mul, ← mul_assoc] at h
  norm_num at h
  exact h

/-- Noether conservation along a given trajectory. The hypothesis on dH
is infinitesimal invariance along that trajectory, for every generator. -/
theorem noether (hω : ω.IsAlt) (hρ : ∀ X, ω.IsSkewAdjoint (ρ X))
    {ψ v : ℝ → S} (hψ : ∀ t, HasDerivAt ψ (v t) t)
    {H : S → ℝ}
    (ham : ∀ t, HasFDerivAt H (ω (v t)).toContinuousLinearMap (ψ t))
    (inv : ∀ t X, fderiv ℝ H (ψ t) (ρ X (ψ t)) = 0) (a b : ℝ) :
    moment ω ρ (ψ a) = moment ω ρ (ψ b) := by
  apply LinearMap.ext
  intro X
  have hzero (t : ℝ) : HasDerivAt (fun s => moment ω ρ (ψ s) X) 0 t := by
    have h := hasDerivAt_moment hω X (hρ X) (hψ t)
    have hi := inv t X
    rw [(ham t).fderiv] at hi
    change ω (v t) (ρ X (ψ t)) = 0 at hi
    rw [← hω.neg_eq, hi, neg_zero] at h
    exact h
  exact is_const_of_deriv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => (hzero t).deriv) a b

section Observables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A differential in finitely many dual coordinates selects a generator.
The test family need not be independent. -/
def generatorOf (b : ι → L) (dF : (ι → ℝ) →L[ℝ] ℝ) : L :=
  ∑ i, dF (Pi.single i 1) • b i

/-- Chain rule for nonlinear functions of finitely many momentum components. -/
theorem observable_derivative (hω : ω.IsAlt) (hρ : ∀ X, ω.IsSkewAdjoint (ρ X))
    (b : ι → L) {F : (ι → ℝ) → ℝ} {dF : (ι → ℝ) →L[ℝ] ℝ}
    {ψ : ℝ → S} {v : S} {t : ℝ} (hψ : HasDerivAt ψ v t)
    (hF : HasFDerivAt F dF (fun i => moment ω ρ (ψ t) (b i))) :
    HasDerivAt (fun s => F (fun i => moment ω ρ (ψ s) (b i)))
      (ω (ρ (generatorOf b dF) (ψ t)) v) t := by
  let f : ℝ → ι → ℝ := fun s i => moment ω ρ (ψ s) (b i)
  let w : ι → ℝ := fun i => ω (ρ (b i) (ψ t)) v
  have hf : HasDerivAt f w t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_moment hω (b i) (hρ _) hψ
  have he : (∑ i, w i • Pi.single i (1 : ℝ)) = w := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hc : dF w = ω (ρ (generatorOf b dF) (ψ t)) v := by
    conv_lhs => rw [← he]
    simp only [generatorOf, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, w]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← hc]
  exact hF.comp_hasDerivAt t hf

/-- Along the Hamiltonian direction of the second pullback, the derivative
of the first is precisely the Lie–Poisson pairing of the two differentials. -/
theorem poisson_observables (hω : ω.IsAlt) (hρ : ∀ X, ω.IsSkewAdjoint (ρ X))
    (b : ι → L) {F G : (ι → ℝ) → ℝ} {dF dG : (ι → ℝ) →L[ℝ] ℝ}
    {ψ : ℝ → S} {t : ℝ}
    (hF : HasFDerivAt F dF (fun i => moment ω ρ (ψ t) (b i)))
    (hG : HasFDerivAt G dG (fun i => moment ω ρ (ψ t) (b i)))
    (hψ : HasDerivAt ψ (ρ (generatorOf b dG) (ψ t)) t) :
    HasDerivAt (fun s => F (fun i => moment ω ρ (ψ s) (b i)))
      (kksForm (moment ω ρ (ψ t)) (generatorOf b dF)
        (generatorOf b (fderiv ℝ G (fun i => moment ω ρ (ψ t) (b i))))) t := by
  rw [hG.fderiv, ← pullback_kks hω hρ]
  exact observable_derivative hω hρ b hψ hF

end Observables

end Dynamics

end InfoGeometry.Geometry.QuadraticLieMomentum
