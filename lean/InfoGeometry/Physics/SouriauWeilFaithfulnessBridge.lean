/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.KleinPinArithmeticSynthesisAdapter
import InfoGeometry.Physics.ChiralPeirceCurvatureGramRefinement
import InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence
import InfoGeometry.Canonical.ModularBernoulliTodd
import InfoGeometry.Canonical.ModularDrazinBernoulliTodd
import InfoGeometry.Canonical.ModularDrazinApplications
import InfoGeometry.Canonical.ModularExprelDrazinTodd
import InfoGeometry.Canonical.FiniteTomitaKuboMori
import InfoGeometry.Canonical.GrandCanonicalSouriauMetric
import InfoGeometry.Canonical.PrimeGibbsModularGeometry
import InfoGeometry.Canonical.PrimeGibbsInfiniteLimit
import InfoGeometry.Canonical.GaloisGibbsBerezinian
import InfoGeometry.Physics.RiemannZetaChargesAndCurrents
import InfoGeometry.Physics.PrimeDistributionalHessian
import InfoGeometry.Physics.MangoldtFenchelDuality
import InfoGeometry.Physics.WeilConvolutionPositivity
import InfoGeometry.Canonical.PrimeConvolutionPositivityBoundary
import InfoGeometry.Physics.PrimeDrumScatteringAndConvexGenerator

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.SouriauWeilFaithfulnessBridge

open scoped BigOperators
open Matrix

/-! ## Section 1: Kubo–Mori, Logarithmic Mean, and Bernoulli–Todd Unification -/

private lemma exprel_canonical_eq_exprelReal (x : ℝ) :
    InfoGeometry.Canonical.ModularLogarithmicMean.exprel x =
      InfoGeometry.Modular.ExprelDrazinTodd.exprelReal x := by
  by_cases hx : x = 0
  · subst hx
    simp [InfoGeometry.Canonical.ModularLogarithmicMean.exprel_zero,
      InfoGeometry.Modular.ExprelDrazinTodd.exprelReal_zero]
  · rw [InfoGeometry.Canonical.ModularLogarithmicMean.exprel_ne_zero_formula hx,
      InfoGeometry.Modular.ExprelDrazinTodd.exprelReal, ite_eq_right hx]

private lemma exprel_canonical_eq_apps (x : ℝ) :
    InfoGeometry.Canonical.ModularLogarithmicMean.exprel x =
      InfoGeometry.Canonical.ModularDrazinApplications.exprelReal x := by
  by_cases hx : x = 0
  · subst hx
    simp [InfoGeometry.Canonical.ModularLogarithmicMean.exprel_zero,
      InfoGeometry.Canonical.ModularDrazinApplications.exprelReal_zero]
  · rw [InfoGeometry.Canonical.ModularLogarithmicMean.exprel_ne_zero_formula hx,
      InfoGeometry.Canonical.ModularDrazinApplications.exprelReal, ite_eq_right hx]

private lemma logMean_canonical_eq_kuboCorresp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InfoGeometry.Canonical.ModularLogarithmicMean.logMean a b =
      InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.logMean a b := by
  by_cases hab : a = b
  · subst hab
    simp [InfoGeometry.Canonical.ModularLogarithmicMean.logMean_same,
      InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.logMean_self]
  · rw [InfoGeometry.Canonical.ModularLogarithmicMean.logMean_formula ha hb hab]
    simp [InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.logMean, hab]

/-- Identification of `FaithfulDensityState.bkmWeight` with `ModularLogarithmicMean.logMean`. -/
theorem bkmWeight_eq_logMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : KuboMoriBogoliubov.FaithfulDensityState ι) (i j : ι) :
    rho.bkmWeight i j =
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean
        (rho.eigenvalues i) (rho.eigenvalues j) := by
  by_cases hij : rho.eigenvalues i = rho.eigenvalues j
  · simp [KuboMoriBogoliubov.FaithfulDensityState.bkmWeight, hij,
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean_same]
  · simp only [KuboMoriBogoliubov.FaithfulDensityState.bkmWeight, hij, ↓reduceIte]
    exact (InfoGeometry.Canonical.ModularLogarithmicMean.logMean_formula
      (rho.p_pos i) (rho.p_pos j) hij).symm

/-- Exact agreement between `FaithfulDensityState.bkmInnerProduct`,
    `FiniteTomitaKuboMori.kuboPair`, and `ChiralPeirceCurvatureGramRefinement.bkmBilinear`
    on all real matrix observables `X, Y : Matrix ι ι ℝ`. -/
theorem bkmInnerProduct_eq_kuboPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rho : KuboMoriBogoliubov.FaithfulDensityState ι) (X Y : Matrix ι ι ℝ) :
    rho.bkmInnerProduct X Y =
        InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair rho.eigenvalues X Y ∧
      rho.bkmBilinForm X Y =
        ChiralPeirceCurvatureGramRefinement.bkmBilinear rho.eigenvalues X Y := by
  have hmain :
      rho.bkmInnerProduct X Y =
        InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair rho.eigenvalues X Y := by
    unfold KuboMoriBogoliubov.FaithfulDensityState.bkmInnerProduct
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair
      InfoGeometry.Canonical.FiniteTomitaKuboMori.hsPair
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboAction
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bkmWeight_eq_logMean rho j i,
      InfoGeometry.Canonical.ModularLogarithmicMean.logMean_symm
        (rho.p_pos j) (rho.p_pos i)]
    simp only [Matrix.of_apply]
    rw [mul_assoc, mul_comm (Y i j)]
  exact ⟨hmain, hmain⟩

/-- Unifies the Kubo–Mori integral mean, modular operator factorization, and the
    Bernoulli/Todd functions across `ModularKuboMoriDrazinCorrespondence`,
    `ModularBernoulliTodd`, `ModularDrazinBernoulliTodd`, `ModularDrazinApplications`,
    and `ModularExprelDrazinTodd` (plus prime-mode Euler factor realization). -/
theorem modular_kuboMori_bernoulli_todd_unification
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ)
    {p β : ℝ} (hp : 1 < p) (hβ : 0 < β)
    {n : ℕ} (U P A B : Matrix (Fin n) (Fin n) ℂ)
    (hU1 : U * U⁻¹ = 1) (hU2 : U⁻¹ * U = 1) :
    InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.bkmIntegralMean a b =
        InfoGeometry.Canonical.ModularLogarithmicMean.logMean a b ∧
      InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.logMean a b =
        b * InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.logMean (a / b) 1 ∧
      InfoGeometry.Canonical.ModularBernoulliTodd.todd x =
        InfoGeometry.Modular.ExprelDrazinTodd.toddReal x ∧
      InfoGeometry.Canonical.ModularDrazinBernoulliTodd.todd x =
        InfoGeometry.Canonical.ModularDrazinApplications.toddReal x ∧
      InfoGeometry.Canonical.ModularBernoulliTodd.todd x -
        InfoGeometry.Canonical.ModularBernoulliTodd.dexpInv x = x ∧
      InfoGeometry.Modular.ExprelDrazinTodd.toddReal (β * Real.log p) / (β * Real.log p) =
        (1 - p ^ (-β))⁻¹ ∧
      Matrix.trace (InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.compressedCurvature
        (U * P * U⁻¹) (U * A * U⁻¹) (U * B * U⁻¹)) =
        Matrix.trace (InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.compressedCurvature
          P A B) := by
  have htodd1 : InfoGeometry.Canonical.ModularBernoulliTodd.todd x =
      InfoGeometry.Modular.ExprelDrazinTodd.toddReal x := by
    rw [InfoGeometry.Canonical.ModularBernoulliTodd.todd,
      InfoGeometry.Modular.ExprelDrazinTodd.toddReal_eq_dexpInvReal_neg,
      InfoGeometry.Modular.ExprelDrazinTodd.dexpInvReal,
      exprel_canonical_eq_exprelReal (-x)]
  have htodd2 : InfoGeometry.Canonical.ModularDrazinBernoulliTodd.todd x =
      InfoGeometry.Canonical.ModularDrazinApplications.toddReal x := by
    conv_lhs => rw [← neg_neg x, InfoGeometry.Canonical.ModularDrazinBernoulliTodd.todd_neg_eq_dexpInv]
    rw [InfoGeometry.Canonical.ModularDrazinBernoulliTodd.dexpInv,
      InfoGeometry.Canonical.ModularDrazinApplications.toddReal,
      exprel_canonical_eq_apps (-x)]
  refine ⟨?_, ?_, htodd1, htodd2, ?_, ?_, ?_⟩
  · rw [InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.bkmIntegralMean_eq_logMean ha hb,
      ← logMean_canonical_eq_kuboCorresp ha hb]
  · exact InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.logMean_modular_factorization ha hb
  · exact InfoGeometry.Canonical.ModularBernoulliTodd.todd_sub_dexpInv x
  · exact InfoGeometry.Modular.ExprelDrazinTodd.toddReal_prime_eulerFactor hp hβ
  · exact InfoGeometry.Canonical.ModularKuboMoriDrazinCorrespondence.trace_compressedCurvature_frame_invariant
      U P A B hU1 hU2

/-- Drazin–Bernoulli–Todd operator identities on `Mode ι` combined with finite-zeta Massieu
    derivative from `ModularDrazinApplications`. -/
theorem modular_drazin_bernoulli_todd_matrix_and_zeta_bridge
    {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    InfoGeometry.Canonical.ModularDrazinBernoulliTodd.dexpInvMatrix p *
        InfoGeometry.Canonical.FaithfulModularDrazin.logMeanOperator p = 1 ∧
      InfoGeometry.Canonical.ModularDrazinBernoulliTodd.toddMatrix p -
        InfoGeometry.Canonical.ModularDrazinBernoulliTodd.dexpInvMatrix p =
        InfoGeometry.Canonical.FaithfulModularDrazin.generator p ∧
      HasDerivAt (InfoGeometry.Canonical.ModularDrazinApplications.finiteZetaMassieu N)
        (-InfoGeometry.Canonical.ModularDrazinApplications.finiteZetaEnergy N β) β :=
  ⟨InfoGeometry.Canonical.ModularDrazinBernoulliTodd.modular_dexpInv_mul_logMean p,
    InfoGeometry.Canonical.ModularDrazinBernoulliTodd.modular_todd_sub_dexpInv p,
    InfoGeometry.Canonical.ModularDrazinApplications.finiteZetaMassieu_hasDerivAt hN β⟩

/-! ## Section 2: Prime-Gibbs Faithful Density State, Souriau Metric, & Galois Invariance -/

/-- Construct a `FaithfulDensityState ι` directly from `PrimeGibbsModularGeometry.gibbs n β`. -/
def primeGibbsFaithfulState {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (n : ι → ℕ) (β : ℝ) : KuboMoriBogoliubov.FaithfulDensityState ι where
  eigenvalues := InfoGeometry.Canonical.PrimeGibbsModularGeometry.gibbs n β
  p_pos := fun i =>
    InfoGeometry.Canonical.SouriauModularGibbs.probability_pos
      (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β) i
  p_sum :=
    InfoGeometry.Canonical.SouriauFiniteGibbsEquivariance.probability_sum
      (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β)

/-- Diagonal evaluation of `HermitianBKMSynthesis.hermitianBKM` at `primeGibbsFaithfulState n β`
    on centered arithmetic energy observables equals `PrimeGibbsModularGeometry.susceptibility n β`
    (the second derivative of the Massieu potential), invariant under Galois relabellings and
    compatible with `GrandCanonicalSouriauMetric` and `KleinPinArithmeticSynthesisAdapter`. -/
theorem primeGibbs_hermitianBKM_eq_susceptibility
    {ι G : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Group G]
    (act : G →* Equiv.Perm ι) (g : G) (n : ι → ℕ) (β : ℝ) :
    let rho := primeGibbsFaithfulState n β
    let cObs : Matrix ι ι ℂ := Matrix.diagonal fun i =>
      (InfoGeometry.Canonical.SouriauModularGibbs.centered
        (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β)
        (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticEnergy n) i : ℂ)
    (InfoGeometry.Canonical.HermitianBKMSynthesis.hermitianBKM rho cObs cObs).re =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β ∧
      InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility
          (fun i => n (act g i)) β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β ∧
      deriv (deriv (InfoGeometry.Canonical.PrimeGibbsModularGeometry.massieu n)) β =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β := by
  intro rho cObs
  have hre_mat :
      InfoGeometry.Canonical.HermitianBKMSynthesis.reMatrix cObs =
        Matrix.diagonal
          (InfoGeometry.Canonical.SouriauModularGibbs.centered
            (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β)
            (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticEnergy n)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [cObs, InfoGeometry.Canonical.HermitianBKMSynthesis.reMatrix]
    · simp [cObs, InfoGeometry.Canonical.HermitianBKMSynthesis.reMatrix, hij]
  have him_mat : InfoGeometry.Canonical.HermitianBKMSynthesis.imMatrix cObs = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [cObs, InfoGeometry.Canonical.HermitianBKMSynthesis.imMatrix]
    · simp [cObs, InfoGeometry.Canonical.HermitianBKMSynthesis.imMatrix, hij]
  have hbkm_re :
      (InfoGeometry.Canonical.HermitianBKMSynthesis.hermitianBKM rho cObs cObs).re =
        rho.bkmInnerProduct
          (InfoGeometry.Canonical.HermitianBKMSynthesis.reMatrix cObs)
          (InfoGeometry.Canonical.HermitianBKMSynthesis.reMatrix cObs) := by
    rw [InfoGeometry.Canonical.HermitianBKMSynthesis.hermitian_re,
      InfoGeometry.Canonical.HermitianBKMSynthesis.realBKM, him_mat]
    simp [KuboMoriBogoliubov.FaithfulDensityState.bkmInnerProduct]
  rw [hbkm_re, hre_mat, (bkmInnerProduct_eq_kuboPair rho _ _).1]
  have hkubo :
      InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair rho.eigenvalues
          (Matrix.diagonal
            (InfoGeometry.Canonical.SouriauModularGibbs.centered
              (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β)
              (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticEnergy n)))
          (Matrix.diagonal
            (InfoGeometry.Canonical.SouriauModularGibbs.centered
              (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β)
              (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticEnergy n))) =
        InfoGeometry.Canonical.PrimeGibbsModularGeometry.susceptibility n β := by
    change InfoGeometry.Canonical.FiniteTomitaKuboMori.kuboPair
        (InfoGeometry.Canonical.SouriauFiniteGibbsEquivariance.probability
          (InfoGeometry.Canonical.ArithmeticLogarithmicDerivation.arithmeticCost n β)) _ _ = _
    rw [InfoGeometry.Canonical.FiniteTomitaKuboMori.kubo_gibbs_covariance]
    rfl
  refine ⟨hkubo,
    InfoGeometry.Canonical.GaloisGibbsBerezinian.galois_relabelled_susceptibility act n g β,
    (InfoGeometry.Canonical.PrimeGibbsModularGeometry.massieu_hessian n β).deriv⟩

/-- Grand-canonical Souriau metric positivity, infinite-cutoff zeta susceptibility limit,
    and descended Klein–Pin arithmetic Weil realization. -/
theorem grandCanonical_infiniteLimit_and_kleinAdapter_bridge
    {X n I Test : Type*}
    [MulAction InfoGeometry.Canonical.KleinPresentedGroup.KleinGroup X]
    [Fintype n] [DecidableEq n] [Fintype I] [DecidableEq I]
    (P : InfoGeometry.Canonical.PrimeCavityEnsembleLegendre.CavityEnsemble)
    {β ν : ℝ} (hadm : InfoGeometry.Canonical.GrandCanonicalSouriauMetric.admissible P β ν)
    (a b : ℝ) {β_lim : ℝ} (hβ_lim : 1 < β_lim)
    (F : InfoGeometry.Physics.KleinPinPolarizedWeilDescent.PolarizedFamily X n)
    (q : InfoGeometry.Canonical.KleinGlobalBerezinianDescent.StrictFactor.BaseQuot (X := X))
    (hn : ∑ i, F.descendedDensity q i = 1) (j : I → ℕ)
    (sigma : I → I) (hs : Function.Involutive sigma)
    (rho : I → ℂ) (hr : ∀ i, rho (sigma i) = ArithmeticModularWeilRealization.criticalMirror (rho i))
    (hi : Function.Injective rho)
    (ht : InfoGeometry.Canonical.SynthesisFaithfulnessCriterion.Transverse
      (KleinPinArithmeticSynthesisAdapter.synthesis F q j)
      (ArithmeticModularWeilRealization.spectralReflection sigma))
    (eval : Test → I → ℂ) (he : Function.Surjective eval) (W : Test → ℝ)
    (hformula : ∀ g, W g =
      (InfoGeometry.Canonical.HermitianBKMSynthesis.hermitianBKM
        (KleinPinArithmeticSynthesisAdapter.density F q hn)
        (KleinPinArithmeticSynthesisAdapter.synthesis F q j (eval g))
        (KleinPinArithmeticSynthesisAdapter.synthesis F q j
          (ArithmeticModularWeilRealization.spectralReflection sigma (eval g)))).re) :
    0 ≤ InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directionalHessian P β ν a b ∧
      Filter.Tendsto
        (fun N : ℕ => deriv (deriv (InfoGeometry.Canonical.PrimeGibbsModularGeometry.massieu
          (InfoGeometry.Canonical.PrimeGibbsInfiniteLimit.positiveLabel N))) β_lim)
        Filter.atTop
        (nhds (InfoGeometry.Canonical.ArithmeticDirichletSusceptibility.zetaSusceptibility β_lim)) ∧
      ((∀ g, 0 ≤ W g) ↔ ∀ i, (rho i).re = 1 / 2) :=
  ⟨InfoGeometry.Canonical.GrandCanonicalSouriauMetric.directional_hessian_nonneg P hadm a b,
    InfoGeometry.Canonical.PrimeGibbsInfiniteLimit.finite_gibbs_to_zeta β_lim hβ_lim,
    KleinPinArithmeticSynthesisAdapter.descended_arithmetic_realization
      F q hn j sigma hs rho hr hi ht eval he W hformula⟩

/-! ## Section 3: Critical Mirror, Prime-Drum Fabry–Pérot Echoes, & Positivity Boundary -/

/-- Unifies `criticalMirror` across `ArithmeticModularWeilRealization`,
    `RiemannZetaChargesAndCurrents`, `PrimeDrumScatteringAndConvexGenerator`, and
    `MangoldtFenchelDuality`, plus the Fabry–Pérot prime Euler-factor identity. -/
theorem criticalMirror_unified_and_half_density_bridge
    (s : ℂ) (hs_im : s.im ≠ 0)
    (k : ℝ) (hne : PrimeDrumScatteringAndConvexGenerator.coulombDistSq s (1 / 2) k ≠ 0)
    {p : ℕ} (hp : 2 ≤ p) {β : ℝ} (hβ : 0 < β) :
    ArithmeticModularWeilRealization.criticalMirror s =
        RiemannZetaChargesAndCurrents.criticalMirror s ∧
      ArithmeticModularWeilRealization.criticalMirror s =
        PrimeDrumScatteringAndConvexGenerator.criticalMirror s ∧
      (ArithmeticModularWeilRealization.criticalMirror s = s ↔ s.re = 1 / 2) ∧
      ((s * (1 - s)).im = 0 ↔ s.re = 1 / 2) ∧
      ‖PrimeDrumScatteringAndConvexGenerator.resonanceSMatrix s
        ((1 / 2 : ℂ) + (k : ℂ) * Complex.I)‖ = 1 ∧
      HasSum (fun m : ℕ => (PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p (β : ℂ)) ^ m)
        (1 - PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p (β : ℂ))⁻¹ ∧
      InfoGeometry.Modular.ExprelDrazinTodd.toddReal (β * Real.log (p : ℝ)) /
          (β * Real.log (p : ℝ)) =
        (1 - (p : ℝ) ^ (-β))⁻¹ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hβ_re : 0 < (β : ℂ).re := by simpa using hβ
  refine ⟨rfl, rfl,
    ArithmeticModularWeilRealization.mirror_fixed_iff s,
    MangoldtFenchelDuality.waveDenom_real_iff_criticalLine s hs_im,
    PrimeDrumScatteringAndConvexGenerator.resonanceSMatrix_unitary_on_criticalLine s k hne,
    PrimeDrumScatteringAndConvexGenerator.eulerFactor_fabryPerot_echo_hasSum hp hβ_re,
    InfoGeometry.Modular.ExprelDrazinTodd.toddReal_prime_eulerFactor hp1 hβ⟩

/-- Contrasts unconditional finite-rank Weil cosine positivity (`WeilConvolutionPositivity`)
    and prime Hessian pairing positivity (`PrimeDistributionalHessian`) with the genuine
    positivity boundary (`PrimeConvolutionPositivityBoundary.prime_atom_not_convolution_positive`
    and `ModularDrazinApplications.signed_oscillatory_witness_not_positive`). -/
theorem weil_positivity_vs_convolution_boundary
    {M R : ℕ} {w γ : Fin R → ℝ} (hw : ∀ r, 0 ≤ w r)
    (pm : Fin M → ℕ × ℕ) (c : Fin M → ℝ)
    (N : ℕ) {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x)
    (p : ℕ) (hp : p.Prime) :
    0 ≤ WeilConvolutionPositivity.weilQuadraticForm w γ
        (fun i => ArithmeticLengthSpectrum.primePowerLength (pm i).1 (pm i).2) c ∧
      0 ≤ PrimeDistributionalHessian.primeHessianPairing N φ ∧
      ConvexOn ℝ Set.univ (MangoldtFenchelDuality.S_potential N) ∧
      (∃ f : ℝ → ℝ, InfoGeometry.Canonical.PrimeConvolutionPositivityBoundary.PositiveDefiniteTest f ∧
        (∫ x, f x ∂(ENNReal.ofReal (Real.log (p : ℝ)) •
          MeasureTheory.Measure.dirac (Real.log (p : ℝ)))) < 0) ∧
      (∃ v : Fin 2 → ℝ,
        (∑ i : Fin 2, v i = 0) ∧
        (∑ i : Fin 2, v i * Real.log (([2, 3] : List ℝ)[i])) < 0) :=
  ⟨WeilConvolutionPositivity.weilQuadraticForm_primeLength_nonneg hw pm c,
    PrimeDistributionalHessian.primeHessianPairing_nonneg N hφ,
    MangoldtFenchelDuality.S_potential_convex N,
    InfoGeometry.Canonical.PrimeConvolutionPositivityBoundary.prime_atom_not_convolution_positive p hp,
    InfoGeometry.Canonical.ModularDrazinApplications.signed_oscillatory_witness_not_positive⟩

end InfoGeometry.Physics.SouriauWeilFaithfulnessBridge
