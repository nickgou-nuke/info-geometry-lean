/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.HermitianBKMSynthesis
import InfoGeometry.Physics.PrimeOperatorCurvatureJet

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.ArithmeticModularWeilRealization
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Physics.PrimeOperatorCurvatureJet
open KuboMoriBogoliubov
open scoped BigOperators

variable {I : Type*}

/-- Linear permutation on complex evaluation data, not a parity operation
on the original test-function space. -/
def spectralReflection (sigma : I → I) : (I → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun v i := v (sigma i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spectralReflection_involutive (sigma : I → I)
    (hs : Function.Involutive sigma) (v : I → ℂ) :
    spectralReflection sigma (spectralReflection sigma v)=v := by
  funext i
  exact congrArg v (hs i)

theorem spectralReflection_eq_id_iff (sigma : I → I) :
    spectralReflection sigma = LinearMap.id ↔ ∀ i, sigma i=i := by
  classical
  constructor
  · intro h i
    by_contra hn
    let v : I → ℂ := fun j => if j=i then 1 else 0
    have hh := congrArg (fun T : (I → ℂ) →ₗ[ℂ] (I → ℂ) => T v i) h
    change v (sigma i)=v i at hh
    simp [v, hn] at hh
  · intro h
    apply LinearMap.ext
    intro v
    funext i
    change v (sigma i)=v i
    rw [h]

def criticalMirror (z : ℂ) : ℂ := 1 - star z

theorem mirror_fixed_iff (z : ℂ) : criticalMirror z = z ↔ z.re = 1/2 := by
  constructor
  · intro h
    have hh := congrArg Complex.re h
    change (1-star z : ℂ).re=z.re at hh
    simp only [Complex.sub_re,Complex.one_re,Complex.star_def,Complex.conj_re] at hh
    linarith
  · intro h
    apply Complex.ext
    · simp [criticalMirror, h]
      norm_num
    · simp [criticalMirror]

theorem reflection_identity_iff_critical (sigma : I → I) (rho : I → ℂ)
    (hr : ∀ i, rho (sigma i)=criticalMirror (rho i))
    (hi : Function.Injective rho) :
    spectralReflection sigma=LinearMap.id ↔ ∀ i, (rho i).re=1/2 := by
  rw [spectralReflection_eq_id_iff]
  constructor
  · intro h i
    apply (mirror_fixed_iff (rho i)).mp
    rw [← hr, h]
  · intro h i
    apply hi
    rw [hr, (mirror_fixed_iff (rho i)).mpr (h i)]

/-- Evaluation of the conjugate-reflected transform: this is an algebraic
intertwiner given the transform identity, not an analytic Mellin theorem. -/
theorem evaluation_reflection {Test : Type*} (F : Test → ℂ → ℂ)
    (J : Test → Test) (rho : I → ℂ) (sigma : I → I)
    (hr : ∀ i, rho (sigma i)=criticalMirror (rho i))
    (hJ : ∀ g z, F (J g) z=star (F g (criticalMirror z))) (g : Test) :
    (fun i => F (J g) (rho i)) =
      fun i => star (spectralReflection sigma (fun j => F g (rho j)) i) := by
  funext i
  change F (J g) (rho i)=star (F g (rho (sigma i)))
  rw [hJ, hr]

/-- The two pole evaluations in the usual normalization; the complete
archimedean functional and explicit formula remain separate analytic tasks. -/
def poleTerm (F : ℂ → ℂ) : ℂ := F 0 + F 1

section Finite
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conditional finite spectral theorem, without requiring full injectivity
of synthesis. Test interpolation and the real explicit-formula identity
are stated openly as hypotheses. -/
theorem finite_arithmetic_modular_weil_realization
    {Test : Type*} (sigma : I → I) (hs : Function.Involutive sigma)
    (rho : I → ℂ) (hr : ∀ i, rho (sigma i)=criticalMirror (rho i))
    (hi : Function.Injective rho)
    (density : FaithfulDensityState n) (S : (I → ℂ) →ₗ[ℂ] Matrix n n ℂ)
    (ht : Transverse S (spectralReflection sigma))
    (eval : Test → I → ℂ) (he : Function.Surjective eval)
    (W : Test → ℝ)
    (hformula : ∀ g, W g =
      (hermitianBKM density (S (eval g)) (S (spectralReflection sigma (eval g)))).re) :
    (∀ g, 0 ≤ W g) ↔ ∀ i, (rho i).re=1/2 := by
  have hcrit := transverse_twisted_nonneg_iff (realBKM density)
    (realBKM_zero density) (realBKM_neg_right density) (realBKM_pos density)
    S (spectralReflection sigma) (spectralReflection_involutive sigma hs) ht
  rw [← reflection_identity_iff_critical sigma rho hr hi, ← hcrit]
  constructor
  · intro h v
    obtain ⟨g, hg⟩ := he v
    have hh := h g
    rw [hformula g, hg] at hh
    exact hh
  · intro h g
    rw [hformula g]
    exact h (eval g)

end Finite

section Family
variable {L : Type*} {n : L → Type*}
  [∀ l, Fintype (n l)] [∀ l, DecidableEq (n l)]

/-- Arbitrarily many finite stages; no analytic limit is inferred. Testing
each stage separately is essential. -/
theorem family_arithmetic_modular_weil_realization
    {Test : L → Type*} (sigma : I → I) (hs : Function.Involutive sigma)
    (rho : I → ℂ) (hr : ∀ i, rho (sigma i)=criticalMirror (rho i))
    (hi : Function.Injective rho) (density : ∀ l, FaithfulDensityState (n l))
    (S : ∀ l, (I → ℂ) →ₗ[ℂ] Matrix (n l) (n l) ℂ)
    (ht : FamilyTransverse S (spectralReflection sigma))
    (eval : ∀ l, Test l → I → ℂ)
    (hcover : ∀ l v, ∃ g : Test l,
      S l (eval l g)=S l v ∧
      S l (spectralReflection sigma (eval l g))=S l (spectralReflection sigma v))
    (W : ∀ l, Test l → ℝ)
    (hformula : ∀ l g, W l g =
      (hermitianBKM (density l) (S l (eval l g))
        (S l (spectralReflection sigma (eval l g)))).re) :
    (∀ l g, 0 ≤ W l g) ↔ ∀ i, (rho i).re=1/2 := by
  have hcrit := family_twisted_nonneg_iff
    (fun l => realBKM (density l)) (fun l => realBKM_zero (density l))
    (fun l => realBKM_neg_right (density l)) (fun l => realBKM_pos (density l))
    S (spectralReflection sigma) (spectralReflection_involutive sigma hs) ht
  rw [← reflection_identity_iff_critical sigma rho hr hi, ← hcrit]
  constructor
  · intro h l v
    obtain ⟨g, hg, htg⟩ := hcover l v
    have hh := h l g
    rw [hformula l g, hg, htg] at hh
    exact hh
  · intro h l g
    rw [hformula l g]
    exact h l (eval l g)

end Family
end InfoGeometry.Physics.ArithmeticModularWeilRealization
