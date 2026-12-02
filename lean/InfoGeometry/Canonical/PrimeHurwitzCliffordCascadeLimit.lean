import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import InfoGeometry.Meta.Architecture
import InfoGeometry.Analysis.DiscreteHurwitzCliffordWavelet
import InfoGeometry.Canonical.PrimeCliffordWaveletXiLimit

/-!
# InfoGeometry.Canonical.PrimeHurwitzCliffordCascadeLimit

Prime-specific Hurwitz--Clifford discrete wavelet cascade convergence,
uniqueness, continuity, and finite-to-limit zero transfer theorems:

* `PrimeHurwitzCliffordCascadeRealization`: links finite discrete cascade partial
  sums `cascadePartial N` to `A.renormZ N` and the Cayley pullback `Xi.xi ∘ cayleyInv`;
* `cascadePartial_tendsto_pointwise`: pointwise convergence `A.renormZ N z → Xi.xi (cayleyInv z)`;
* `cascadeLimit_continuous` & `xi_cayley_continuous`: continuity of the limit
  and Cayley-pulled-back `xi` from locally uniform convergence of holomorphic partials;
* `cascadeLimit_unique`: uniqueness of the limit function;
* `renormZ_eventually_ne_zero_of_xi_ne_zero` & `Z_eventually_ne_zero_of_xi_ne_zero`:
  contrapositive zero transfer guaranteeing nonvanishing of finite Lee--Yang
  partition functions away from limit zeros.
-/

noncomputable section

namespace InfoGeometry.Canonical.PrimeHurwitzCliffordCascadeLimit

open InfoGeometry.Analysis.DiscreteHurwitzCliffordWavelet
open InfoGeometry.Canonical.PrimeCliffordWaveletXiLimit

/-- Prime-specific realization of the renormalized approximants as discrete
Hurwitz--Clifford cascade partial sums. -/
@[rep_depth operator]
structure PrimeHurwitzCliffordCascadeRealization
    (F : ParaunitaryCliffordFilterBank)
    (C : CliffordCascadeSystem F)
    (A : PrimeLeeYangApproximants)
    (Xi : CompletedXiFunction) where

  /-- Finite discrete cascade partial reconstruction. -/
  cascadePartial : ℕ → ℂ → ℂ

  /-- The finite cascade partial sums are exactly the renormalized approximants. -/
  partial_eq_renormZ :
    ∀ N z, cascadePartial N z = A.renormZ N z

  /-- Holomorphicity of the finite discrete cascade partial sums. -/
  holomorphicPartials :
    ∀ N, Differentiable ℂ (cascadePartial N)

  /-- Local boundedness needed for Montel/normal-family arguments. -/
  locallyUniformBounded :
    ∀ K : Set ℂ, IsCompact K →
      ∃ C : ℝ, ∀ N z, z ∈ K → ‖cascadePartial N z‖ ≤ C

  /-- Compact-uniform tail control on every compact subset of the Cayley chart. -/
  compactUniformTailControl :
    ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ N₀, ∀ m n, N₀ ≤ m → N₀ ≤ n →
        ∀ z, z ∈ K → ‖cascadePartial m z - cascadePartial n z‖ < ε

  /-- The candidate locally uniform cascade limit. -/
  cascadeLimit : ℂ → ℂ

  /-- Full cascade reconstruction equals the Cayley pullback of `xi`. -/
  reconstruction_eq_xi_cayley :
    ∀ z : ℂ,
      cascadeLimit z = Xi.xi (cayleyInv z)

  /-- Final Hurwitz-ready convergence statement to be proved by a concrete model. -/
  locallyUniformRenormalizedLimit :
    TendstoLocallyUniformly cascadePartial cascadeLimit Filter.atTop

section AnalyticTransfer

variable {F : ParaunitaryCliffordFilterBank}
variable {C : CliffordCascadeSystem F}
variable {A : PrimeLeeYangApproximants}
variable {Xi : CompletedXiFunction}

private theorem locallyUniform_tendsto_at
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : TendstoLocallyUniformly G g Filter.atTop) (z : ℂ) :
    Filter.Tendsto (fun N => G N z) Filter.atTop (nhds (g z)) := by
  rw [Uniform.tendsto_nhds_right]
  intro u hu
  obtain ⟨t, ht, hEv⟩ := h u hu z
  exact hEv.mono fun N hN => hN z (mem_of_mem_nhds ht)

/-- Pointwise convergence of the renormalized Lee--Yang approximants `A.renormZ N z`
to `Xi.xi (cayleyInv z)`. -/
theorem renormZ_tendsto_xi_cayley
    (R : PrimeHurwitzCliffordCascadeRealization F C A Xi) (z : ℂ) :
    Filter.Tendsto (fun N => A.renormZ N z) Filter.atTop (nhds (Xi.xi (cayleyInv z))) := by
  have hpt := locallyUniform_tendsto_at R.locallyUniformRenormalizedLimit z
  rw [R.reconstruction_eq_xi_cayley z] at hpt
  exact hpt.congr (fun N => R.partial_eq_renormZ N z)

/-- Continuity of the cascade limit from locally uniform convergence of
holomorphic (hence continuous) finite partials. -/
theorem cascadeLimit_continuous
    (R : PrimeHurwitzCliffordCascadeRealization F C A Xi) :
    Continuous R.cascadeLimit :=
  R.locallyUniformRenormalizedLimit.continuous
    (Filter.Frequently.of_forall fun N => (R.holomorphicPartials N).continuous)

/-- Continuity of the Cayley pullback `z ↦ Xi.xi (cayleyInv z)`. -/
theorem xi_cayley_continuous
    (R : PrimeHurwitzCliffordCascadeRealization F C A Xi) :
    Continuous (fun z : ℂ => Xi.xi (cayleyInv z)) := by
  have hcongr : (fun z : ℂ => Xi.xi (cayleyInv z)) = R.cascadeLimit := by
    funext z
    exact (R.reconstruction_eq_xi_cayley z).symm
  rw [hcongr]
  exact cascadeLimit_continuous R

/-- Uniqueness of the locally uniform limit function on `ℂ`. -/
theorem cascadeLimit_unique
    (R₁ R₂ : PrimeHurwitzCliffordCascadeRealization F C A Xi) (z : ℂ) :
    R₁.cascadeLimit z = R₂.cascadeLimit z := by
  have h1 := locallyUniform_tendsto_at R₁.locallyUniformRenormalizedLimit z
  have h2 := locallyUniform_tendsto_at R₂.locallyUniformRenormalizedLimit z
  have h2' : Filter.Tendsto (fun N => R₁.cascadePartial N z) Filter.atTop (nhds (R₂.cascadeLimit z)) :=
    h2.congr fun N => (R₂.partial_eq_renormZ N z).trans (R₁.partial_eq_renormZ N z).symm
  exact tendsto_nhds_unique h1 h2'

/-- Nonvanishing of `Xi.xi (cayleyInv z)` guarantees eventual nonvanishing of the
renormalized Lee--Yang approximants `A.renormZ N z`. -/
theorem renormZ_eventually_ne_zero_of_xi_ne_zero
    (R : PrimeHurwitzCliffordCascadeRealization F C A Xi) {z : ℂ}
    (hne : Xi.xi (cayleyInv z) ≠ 0) :
    ∀ᶠ N in Filter.atTop, A.renormZ N z ≠ 0 :=
  (renormZ_tendsto_xi_cayley R z).eventually_ne hne

/-- Nonvanishing of `Xi.xi (cayleyInv z)` guarantees eventual nonvanishing of the
unrenormalized prime Lee--Yang partition functions `A.Z N z`. -/
theorem Z_eventually_ne_zero_of_xi_ne_zero
    (R : PrimeHurwitzCliffordCascadeRealization F C A Xi) {z : ℂ}
    (hne : Xi.xi (cayleyInv z) ≠ 0) :
    ∀ᶠ N in Filter.atTop, A.Z N z ≠ 0 := by
  filter_upwards [renormZ_eventually_ne_zero_of_xi_ne_zero R hne] with N hren hZ
  apply hren
  simp [PrimeLeeYangApproximants.renormZ, hZ]

end AnalyticTransfer

end InfoGeometry.Canonical.PrimeHurwitzCliffordCascadeLimit
