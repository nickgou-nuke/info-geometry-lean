import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.FDeriv.Basic
import InfoGeometry.Meta.Architecture
import InfoGeometry.Analysis.CliffordWaveletTransform

/-!
# InfoGeometry.Canonical.PrimeCliffordWaveletXiLimit

Prime-specific Clifford wavelet limit socket.

This file connects the Clifford-wavelet reconstruction machinery to the
renormalized prime Lee--Yang approximants.

Scope: this module proves pointwise and continuous limit reconstruction along the
Clifford-wavelet partial sums into `Xi.xi ∘ cayleyInv` from the supplied
locally uniform convergence realization, keeping the global RH conjecture
outside this finite/realization layer.
-/

noncomputable section

namespace InfoGeometry.Canonical.PrimeCliffordWaveletXiLimit

open InfoGeometry.Analysis.CliffordWaveletTransform

/-- Cayley inverse used in the RH/Lee--Yang bridge. -/
@[rep_depth operator]
def cayleyInv (z : ℂ) : ℂ :=
  z / (1 + z)

/-- Abstract completed-`xi` function.

The concrete owner should later replace this by the completed Riemann `xi`
function.
-/
@[rep_depth operator]
structure CompletedXiFunction where
  xi : ℂ → ℂ
  nontrivial : ∃ s, xi s ≠ 0

/-- Prime Lee--Yang approximants with nonvanishing renormalization. -/
@[rep_depth operator]
structure PrimeLeeYangApproximants where
  Z : ℕ → ℂ → ℂ
  R : ℕ → ℂ → ℂ
  renorm_nonzero : ∀ N z, R N z ≠ 0

/-- Renormalized approximant. -/
@[rep_depth operator]
def PrimeLeeYangApproximants.renormZ
    (A : PrimeLeeYangApproximants) (N : ℕ) (z : ℂ) : ℂ :=
  A.R N z * A.Z N z

/-- Clifford wavelet realization of the prime approximants.

This is the new Hestenes--Krein/colimit bridge: the prime approximants are not
arbitrary functions; they are finite Clifford-wavelet reconstructions / partial
sums.
-/
@[rep_depth operator]
structure PrimeCliffordWaveletRealization
    (W : CliffordWaveletModel)
    (A : PrimeLeeYangApproximants)
    (Xi : CompletedXiFunction) where

  /-- The prime signal reconstructed by the Clifford wavelet transform. -/
  primeSignal : W.Signal

  /-- Finite wavelet partial sum / cutoff readout. -/
  waveletPartial : ℕ → ℂ → ℂ

  /-- The finite wavelet partial sums match the renormalized approximants. -/
  partial_eq_renormZ :
    ∀ N z, waveletPartial N z = A.renormZ N z

  /-- Each finite wavelet partial is complex differentiable. -/
  holomorphicPartials :
    ∀ N, Differentiable ℂ (waveletPartial N)

  /-- The finite partials are uniformly bounded on compact subsets. -/
  locallyUniformBounded :
    ∀ K : Set ℂ, IsCompact K →
      ∃ C : ℝ, ∀ N z, z ∈ K → ‖waveletPartial N z‖ ≤ C

  /-- The partials are Cauchy uniformly on every compact subset. -/
  compactUniformTailControl :
    ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ N₀, ∀ m n, N₀ ≤ m → N₀ ≤ n →
        ∀ z, z ∈ K → ‖waveletPartial m z - waveletPartial n z‖ < ε

  /-- The candidate locally uniform limit. -/
  waveletLimit : ℂ → ℂ

  /-- Identification of the full wavelet reconstruction with completed `xi`. -/
  reconstruction_eq_xi_cayley :
    ∀ z : ℂ,
      waveletLimit z = Xi.xi (cayleyInv z)

  /-- The analytic conclusion needed by the Hurwitz bridge. -/
  locallyUniformRenormalizedLimit :
    TendstoLocallyUniformly waveletPartial waveletLimit Filter.atTop

/-- Extract the Hurwitz-ready convergence witness from the Clifford wavelet
realization. -/
@[rep_depth operator]
def locallyUniformLimit_of_cliffordWaveletRealization
    (W : CliffordWaveletModel)
    (A : PrimeLeeYangApproximants)
    (Xi : CompletedXiFunction)
    (R : PrimeCliffordWaveletRealization W A Xi) :
    TendstoLocallyUniformly R.waveletPartial R.waveletLimit Filter.atTop :=
  R.locallyUniformRenormalizedLimit

private theorem locallyUniform_tendsto_at
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : TendstoLocallyUniformly G g Filter.atTop) (z : ℂ) :
    Filter.Tendsto (fun N => G N z) Filter.atTop (nhds (g z)) := by
  rw [Uniform.tendsto_nhds_right]
  intro u hu
  obtain ⟨t, ht, hEv⟩ := h u hu z
  exact hEv.mono fun N hN => hN z (mem_of_mem_nhds ht)

/-- Pointwise convergence of the renormalized prime approximants `A.renormZ N z`
to `Xi.xi (cayleyInv z)` from the Clifford wavelet realization. -/
@[rep_depth operator]
theorem renormZ_tendsto_xi_cayley
    {W : CliffordWaveletModel} {A : PrimeLeeYangApproximants} {Xi : CompletedXiFunction}
    (R : PrimeCliffordWaveletRealization W A Xi) (z : ℂ) :
    Filter.Tendsto (fun N => A.renormZ N z) Filter.atTop (nhds (Xi.xi (cayleyInv z))) := by
  have hpt := locallyUniform_tendsto_at R.locallyUniformRenormalizedLimit z
  rw [R.reconstruction_eq_xi_cayley z] at hpt
  exact hpt.congr (fun N => R.partial_eq_renormZ N z)

/-- Continuity of the limiting wavelet reconstruction and of `z ↦ Xi.xi (cayleyInv z)`. -/
@[rep_depth operator]
theorem waveletLimit_and_xi_cayley_continuous
    {W : CliffordWaveletModel} {A : PrimeLeeYangApproximants} {Xi : CompletedXiFunction}
    (R : PrimeCliffordWaveletRealization W A Xi) :
    Continuous R.waveletLimit ∧ Continuous (fun z : ℂ => Xi.xi (cayleyInv z)) := by
  have hcont : Continuous R.waveletLimit :=
    R.locallyUniformRenormalizedLimit.continuous
      (Filter.Frequently.of_forall fun N => (R.holomorphicPartials N).continuous)
  refine ⟨hcont, ?_⟩
  have heq : (fun z : ℂ => Xi.xi (cayleyInv z)) = R.waveletLimit := by
    funext z
    exact (R.reconstruction_eq_xi_cayley z).symm
  rw [heq]
  exact hcont

/-- Uniqueness of the locally uniform wavelet limit function across realizations. -/
@[rep_depth operator]
theorem waveletLimit_unique
    {W : CliffordWaveletModel} {A : PrimeLeeYangApproximants} {Xi : CompletedXiFunction}
    (R₁ R₂ : PrimeCliffordWaveletRealization W A Xi) (z : ℂ) :
    R₁.waveletLimit z = R₂.waveletLimit z := by
  have h1 := locallyUniform_tendsto_at R₁.locallyUniformRenormalizedLimit z
  have h2 := locallyUniform_tendsto_at R₂.locallyUniformRenormalizedLimit z
  have h2' : Filter.Tendsto (fun N => R₁.waveletPartial N z) Filter.atTop (nhds (R₂.waveletLimit z)) :=
    h2.congr fun N => (R₂.partial_eq_renormZ N z).trans (R₁.partial_eq_renormZ N z).symm
  exact tendsto_nhds_unique h1 h2'

end InfoGeometry.Canonical.PrimeCliffordWaveletXiLimit
