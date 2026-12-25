/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GradedSpectralResolvent
import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
import InfoGeometry.Canonical.GradedPeirceModularIndex
import InfoGeometry.Canonical.GaloisSpectralTraceResolvent
import InfoGeometry.Canonical.KleinPinSpectralEquivariance
import InfoGeometry.Canonical.GaloisInvariantSpectralMetric
import InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses
import InfoGeometry.Arithmetic.SpectralErlangenBerezinian

/-!
# Graded Spectral Resolvent, Galois Invariant Metric, and Riemann Hypothesis Bridge

Unifies the canonical `GradedArithmeticSpectralResolvent` stack and
`GaloisInvariantSpectralMetric` with the arithmetic modules
`GaloisGroupsAndRiemannHypotheses` and `SpectralErlangenBerezinian`:

1. **Prime Cavity, Artin Inverse Euler, and Weyl Metric Identification**:
   Definitional agreement of `transfer` with `localPrimeCavityOp`,
   `artinLocalInvEuler`, `artinFrobeniusEchoTrace`, and `weylGaloisMetric`,
   plus scaled isometry and eigenvalue norm laws for `localPrimeCavityOp`.
2. **Weyl Unit-Circle Spectrum, Graded von Mangoldt–Artin, and Cyclotomic Dirichlet Lift**:
   Combines finite-group unitarity (in both even and odd sectors) with the local
   graded von Mangoldt echo derivative and lifts `galoisToDirichlet q K χ` to a
   `1 × 1` matrix representation of `Gal(K/ℚ)`.
3. **Berezinian, Drazin Radical, Modular Index, Klein–Pin, and Conditional RH**:
   Connects `spectralBerezinian` / `supertrace` with `gradedBerezinian` /
   `gradedSupertrace`, unifies the Drazin radical pole, Fredholm index residue,
   and Klein–Pin anomaly class with conditional `RiemannHypothesis` and
   positive-metric critical-line localization (including graded Weil Frobenius).
4. **OpenGauss T16 Non-Commutativity Witnesses**:
   Explicit `Mat₂(ℂ)` and `Mat₂(ℝ)` non-commuting pairs.

## Scope Boundary

Local Galois unitarity, finite-dimensional graded Jacobi/Drazin/Berezinian identities,
and the modular Klein–Pin anomaly are proved unconditionally. Global spectral
realization of the nontrivial zeros of `riemannZeta` with a positive invariant
metric remains an explicit hypothesis in all conditional RH theorems.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge

open Matrix
open scoped BigOperators ArithmeticFunction ComplexOrder

section PrimeCavityAndWeylMetricIdentification

/-- Exact identification of the canonical transfer operator with the Erlangen prime cavity operator. -/
theorem transfer_eq_localPrimeCavityOp {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    InfoGeometry.Canonical.GaloisSpectralTraceResolvent.transfer ρ p s σ =
      InfoGeometry.Arithmetic.SpectralErlangenBerezinian.localPrimeCavityOp ρ p s σ := rfl

/-- Exact identification of `artinLocalInvEuler` across arithmetic and canonical modules. -/
theorem artinLocalInvEuler_bridge {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ p s σ =
      InfoGeometry.Canonical.GaloisPrimeEcho.artinLocalInvEuler ρ p s σ ∧
    InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρ p s σ =
      (1 - InfoGeometry.Canonical.GaloisSpectralTraceResolvent.transfer ρ p s σ).det :=
  ⟨rfl, rfl⟩

/-- Exact identification of `artinFrobeniusEchoTrace` across arithmetic and canonical modules. -/
theorem artinFrobeniusEchoTrace_bridge {G : Type*} [Group G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (σ : G) (m : ℕ) :
    InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace ρ σ m =
      InfoGeometry.Canonical.GaloisPrimeEcho.artinFrobeniusEchoTrace ρ σ m := rfl

/-- Exact identification of the averaged Weyl–Galois positive-definite metric. -/
theorem weylGaloisMetric_bridge {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) :
    InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρ =
      InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.weylGaloisMetric ρ := rfl

/-- The Erlangen prime cavity operator is a scaled isometry in the Weyl–Galois metric. -/
theorem localPrimeCavityOp_metric_scale {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    (InfoGeometry.Arithmetic.SpectralErlangenBerezinian.localPrimeCavityOp ρ p s σ)ᴴ *
      InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.weylGaloisMetric ρ *
      InfoGeometry.Arithmetic.SpectralErlangenBerezinian.localPrimeCavityOp ρ p s σ =
      ((‖PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s‖ ^ 2 : ℝ) : ℂ) •
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.weylGaloisMetric ρ :=
  InfoGeometry.Canonical.GaloisInvariantSpectralMetric.transfer_metric_scale ρ p s σ

/-- Every eigenvalue of `localPrimeCavityOp` has norm `‖primeRoundTripAmp p s‖`
(strictly `< 1` for `p ≥ 2`, `Re(s) > 0`). -/
theorem localPrimeCavityOp_eigenvalue_norm {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) {p : ℕ} (hp : 2 ≤ p)
    {s : ℂ} (hs : 0 < s.re) (σ : G)
    {α : ℂ} {v : Fin d → ℂ} (hv : v ≠ 0)
    (heig : InfoGeometry.Arithmetic.SpectralErlangenBerezinian.localPrimeCavityOp ρ p s σ *ᵥ v =
      α • v) :
    ‖α‖ = ‖PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s‖ ∧ ‖α‖ < 1 :=
  ⟨InfoGeometry.Canonical.GaloisInvariantSpectralMetric.transfer_eigenvalue_norm
      ρ p s σ hv heig,
   InfoGeometry.Canonical.GaloisInvariantSpectralMetric.transfer_eigenvalue_strict_contraction
      ρ hp hs σ hv heig⟩

/-- Graded Artin inverse Euler factor equals the ratio of the arithmetic local inverse Euler factors. -/
theorem gradedArtinInvEuler_eq_ratio {G : Type*} [Group G] {d e : ℕ}
    (ρE : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (ρO : G →* (Matrix (Fin e) (Fin e) ℂ)ˣ) (p : ℕ) (s : ℂ) (σ : G) :
    InfoGeometry.Canonical.GaloisSpectralTraceResolvent.gradedArtinInvEuler ρE ρO p s σ =
      InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρE p s σ /
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler ρO p s σ := rfl

/-- Conjugacy invariance of the graded Artin inverse Euler factor. -/
theorem gradedArtinInvEuler_conj_invariant {G : Type*} [Group G] {d e : ℕ}
    (ρE : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (ρO : G →* (Matrix (Fin e) (Fin e) ℂ)ˣ) (p : ℕ) (s : ℂ) (g σ : G) :
    InfoGeometry.Canonical.GaloisSpectralTraceResolvent.gradedArtinInvEuler ρE ρO p s
        (g * σ * g⁻¹) =
      InfoGeometry.Canonical.GaloisSpectralTraceResolvent.gradedArtinInvEuler ρE ρO p s σ := by
  rw [gradedArtinInvEuler_eq_ratio, gradedArtinInvEuler_eq_ratio,
    InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler_conj_invariant,
    InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler_conj_invariant]

end PrimeCavityAndWeylMetricIdentification

section WeylSpectrumAndCyclotomicDirichlet

/-- Graded unit-circle purity together with the local von Mangoldt–Artin echo derivative
stated in terms of `GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace`. -/
theorem graded_artin_weyl_and_mangoldt_correspondence
    {G : Type*} [Group G] [Fintype G] {d e : ℕ}
    (ρE : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ)
    (ρO : G →* (Matrix (Fin e) (Fin e) ℂ)ˣ)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) (σ : G) :
    (∀ {α : ℂ} {v : Fin d → ℂ}, v ≠ 0 →
      (ρE σ : Matrix (Fin d) (Fin d) ℂ) *ᵥ v = α • v → ‖α‖ = 1) ∧
    (∀ {β : ℂ} {w : Fin e → ℂ}, w ≠ 0 →
      (ρO σ : Matrix (Fin e) (Fin e) ℂ) *ᵥ w = β • w → ‖β‖ = 1) ∧
    deriv (fun t =>
      InfoGeometry.Canonical.GaloisSpectralTraceResolvent.gradedArtinInvEuler ρE ρO p t σ) s /
      InfoGeometry.Canonical.GaloisSpectralTraceResolvent.gradedArtinInvEuler ρE ρO p s σ =
      ∑' j : ℕ, ((Λ (p ^ (j + 1)) : ℝ) : ℂ) *
        PrimeDrumScatteringAndConvexGenerator.primeRoundTripAmp p s ^ (j + 1) *
        (InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace
            ρE σ (j + 1) -
          InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinFrobeniusEchoTrace
            ρO σ (j + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α v hv heig
    exact InfoGeometry.Canonical.GaloisInvariantSpectralMetric.artinGalois_eigenvalue_unit_circle
      ρE σ hv heig
  · intro β w hw heig
    exact InfoGeometry.Canonical.GaloisInvariantSpectralMetric.artinGalois_eigenvalue_unit_circle
      ρO σ hw heig
  · exact InfoGeometry.Canonical.GaloisSpectralTraceResolvent.graded_mangoldt_artin_correspondence
      ρE ρO hp hs σ

/-- Lift a Dirichlet character `χ` (with `χ 1 = 1`) along the `q`-th cyclotomic Galois
isomorphism `Gal(K/ℚ) ≃ (ZMod q)ˣ` to a `1 × 1` matrix representation. -/
def cyclotomic_dirichlet_1d_rep (q : ℕ) [NeZero q] (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {q} ℚ K] (χ : DirichletCharacter ℂ q) (hχ1 : χ 1 = 1) :
    (K ≃ₐ[ℚ] K) →* (Matrix (Fin 1) (Fin 1) ℂ)ˣ where
  toFun σ :=
    { val := Matrix.of fun _ _ =>
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ
      inv := Matrix.of fun _ _ =>
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χ σ⁻¹
      val_inv := by
        ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
        rw [← InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet_mul,
          mul_inv_cancel]
        unfold InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
        rw [map_one, Units.val_one, hχ1]
      inv_val := by
        ext i j
        fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.one_apply_eq]
        rw [← InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet_mul,
          inv_mul_cancel]
        unfold InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
        rw [map_one, Units.val_one, hχ1] }
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Units.val_one, Matrix.one_apply_eq, Matrix.of_apply]
    unfold InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet
    rw [map_one, Units.val_one, hχ1]
  map_mul' σ τ := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply]
    exact InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet_mul
      q K χ σ τ

/-- Applying the Weyl metric and graded inverse Euler machinery to a pair of
cyclotomic Dirichlet characters yields a positive-definite invariant metric and
explicit graded Dirichlet factor. -/
theorem cyclotomic_dirichlet_graded_artin (q : ℕ) [NeZero q] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {q} ℚ K]
    (χE χO : DirichletCharacter ℂ q) (hE1 : χE 1 = 1) (hO1 : χO 1 = 1)
    (p : ℕ) (s : ℂ) (σ : K ≃ₐ[ℚ] K) :
    let ρE := cyclotomic_dirichlet_1d_rep q K χE hE1
    let ρO := cyclotomic_dirichlet_1d_rep q K χO hO1
    (InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric ρE).PosDef ∧
    InfoGeometry.Canonical.GaloisSpectralTraceResolvent.gradedArtinInvEuler ρE ρO p s σ =
      (1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) *
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χE σ) /
      (1 - Complex.exp (-((Real.log (p : ℝ) : ℂ) * s)) *
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.galoisToDirichlet q K χO σ) := by
  intro ρE ρO
  refine ⟨(InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weylGaloisMetric_posDef_and_invariant
    ρE).1, ?_⟩
  rw [gradedArtinInvEuler_eq_ratio]
  unfold InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.artinLocalInvEuler
  simp only [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
    smul_eq_mul, ρE, ρO, cyclotomic_dirichlet_1d_rep, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply]

end WeylSpectrumAndCyclotomicDirichlet

section BerezinianDrazinModularKleinAndRH

/-- Exact identification of `spectralBerezinian` with `gradedBerezinian` over `ℂ`. -/
theorem spectralBer_eq_gradedBerezinian {p q : ℕ}
    (E : Matrix (Fin p) (Fin p) ℂ) (O : Matrix (Fin q) (Fin q) ℂ) (z : ℂ) :
    InfoGeometry.Canonical.GradedSpectralResolvent.spectralBerezinian E O z =
      InfoGeometry.Arithmetic.SpectralErlangenBerezinian.gradedBerezinian
        (z • 1 - E) (z • 1 - O) := rfl

/-- Exact identification of `supertrace` with `gradedSupertrace` over `ℂ`. -/
theorem supertrace_eq_gradedSupertrace {p q : ℕ}
    (E : Matrix (Fin p) (Fin p) ℂ) (O : Matrix (Fin q) (Fin q) ℂ) :
    InfoGeometry.Canonical.GradedSpectralResolvent.supertrace E O =
      InfoGeometry.Arithmetic.SpectralErlangenBerezinian.gradedSupertrace E O := rfl

/-- Connects `GaloisInvariantSpectralMetric.spectral_RH_of_positive_metric` directly to
Mathlib's native `RiemannHypothesis`, collapsing the virtual mirror and minimizing the
prime-drum envelope. -/
theorem positive_metric_spectral_realization_implies_RH_and_mirror_collapse
    {d : ℕ} {q : ℝ} (hq : 1 < q)
    (H F : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosDef)
    (hF : Fᴴ * H * F = (q : ℂ) • H)
    (realization : ∀ s : ℂ, riemannZeta s = 0 →
      ((¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) ∧ s ≠ 1) →
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ F *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v) :
    _root_.RiemannHypothesis ∧
      ∀ ρ : ℂ, riemannZeta ρ = 0 →
        (¬ ∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1)) → ρ ≠ 1 →
        ρ.re = 1 / 2 ∧
          InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.criticalMirror ρ = ρ ∧
          (∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0) ∧
          (∀ x : ℝ, 1 < x →
            max (x ^ ρ.re)
              (x ^ (InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.criticalMirror ρ).re) =
              Real.sqrt x) := by
  have hRH : _root_.RiemannHypothesis := fun s hz htriv hs1 =>
    InfoGeometry.Canonical.GaloisInvariantSpectralMetric.spectral_RH_of_positive_metric
      hq riemannZeta (fun w => (¬ ∃ n : ℕ, w = -2 * ((n : ℂ) + 1)) ∧ w ≠ 1)
      H F hH hF realization s hz ⟨htriv, hs1⟩
  exact ⟨hRH, fun ρ hz htriv hs1 =>
    InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.riemannHypothesis_collapses_virtual_mirror_and_minimizes_drum_envelope
      hRH hz htriv hs1⟩

/-- Graded Weil Frobenius purity: if both even and odd sectors satisfy scaled positive-metric
invariance `Fᴴ H F = q • H` (`q > 1`, `H.PosDef`), then every eigenvalue `exp(s log q)` of
either sector lies on the critical line `Re(s) = 1/2`. -/
theorem weil_graded_frobenius_criticalLine
    {p qdim : ℕ} {q : ℝ} (hq : 1 < q)
    (HE FE : Matrix (Fin p) (Fin p) ℂ) (hHE : HE.PosDef) (hFE : FEᴴ * HE * FE = (q : ℂ) • HE)
    (HO FO : Matrix (Fin qdim) (Fin qdim) ℂ) (hHO : HO.PosDef) (hFO : FOᴴ * HO * FO = (q : ℂ) • HO) :
    (∀ {s : ℂ} {v : Fin p → ℂ}, v ≠ 0 →
      FE *ᵥ v = Complex.exp ((Real.log q : ℂ) * s) • v → s.re = 1 / 2) ∧
    (∀ {s : ℂ} {w : Fin qdim → ℂ}, w ≠ 0 →
      FO *ᵥ w = Complex.exp ((Real.log q : ℂ) * s) • w → s.re = 1 / 2) :=
  ⟨fun hv heig =>
      InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weil_metric_frobenius_implies_criticalLine
        hq HE FE hHE hFE hv heig,
   fun hw heig =>
      InfoGeometry.Canonical.GaloisInvariantSpectralMetric.weil_metric_frobenius_implies_criticalLine
        hq HO FO hHO hFO hw heig⟩

/-- Unified synthesis connecting:
1. the graded Drazin–Peirce resolvent decomposition,
2. the modular Fredholm index as both analytic spectral residue and Drazin radical supertrace,
3. the Klein–Pin Berezinian anomaly class `[(ind mod 2) * defect]`, and
4. conditional mirror collapse from a real spectral realization of `riemannZeta`. -/
theorem drazin_modular_klein_and_real_spectral_rh_synthesis
    (m n : ℕ) (H z : ℝ) (hH0 : H ≠ 0) (hz0 : z ≠ 0) (hzH : z ≠ H)
    (E : InfoGeometry.Canonical.KleinPinProjectiveLift.ProjectiveLift
      (Matrix (InfoGeometry.Canonical.GradedPeirceModularIndex.Mode m)
        (InfoGeometry.Canonical.GradedPeirceModularIndex.Mode m) ℝ)ˣ)
    (O : InfoGeometry.Canonical.KleinPinProjectiveLift.ProjectiveLift
      (Matrix (InfoGeometry.Canonical.GradedPeirceModularIndex.Mode n)
        (InfoGeometry.Canonical.GradedPeirceModularIndex.Mode n) ℝ)ˣ)
    (hc : InfoGeometry.Canonical.KleinPinMultiplierComparison.defect E.multiplier =
      InfoGeometry.Canonical.KleinPinMultiplierComparison.defect O.multiplier)
    (D : ℂ → ℂ)
    (hcorr : ∀ s : ℂ, riemannZeta s = 0 →
      (¬ ∃ k : ℕ, s = -2 * ((k : ℂ) + 1)) → s ≠ 1 →
      D ((s - 1 / 2) / Complex.I) = 0)
    (hreal : ∀ t : ℂ, D t = 0 → t.im = 0) :
    (deriv (InfoGeometry.Canonical.GradedSpectralResolvent.spectralBerezinian
        (InfoGeometry.Canonical.GradedPeirceModularIndex.modularMatrix m H)
        (InfoGeometry.Canonical.GradedPeirceModularIndex.modularMatrix n H)) z /
      InfoGeometry.Canonical.GradedSpectralResolvent.spectralBerezinian
        (InfoGeometry.Canonical.GradedPeirceModularIndex.modularMatrix m H)
        (InfoGeometry.Canonical.GradedPeirceModularIndex.modularMatrix n H) z =
      (((InfoGeometry.Canonical.ArithmeticModularFredholmFamily.modularCLM m n H).index : ℤ) : ℝ) / z) ∧
    (InfoGeometry.Canonical.GradedSpectralResolvent.supertrace
      (InfoGeometry.Canonical.GradedPeirceModularIndex.modularDrazin m H hH0).radical
      (InfoGeometry.Canonical.GradedPeirceModularIndex.modularDrazin n H hH0).radical =
      (((InfoGeometry.Canonical.ArithmeticModularFredholmFamily.modularCLM m n H).index : ℤ) : ℝ)) ∧
    (groupCohomology.H2π InfoGeometry.Canonical.KleinBerezinianCocycle.Coeff
      (InfoGeometry.Canonical.KleinPinMultiplierComparison.nativeCocycle
        (InfoGeometry.Canonical.KleinPinMultiplierComparison.subtract
          (InfoGeometry.Canonical.KleinPinSpectralEquivariance.dimensionMultiplier
            (Fintype.card (InfoGeometry.Canonical.GradedPeirceModularIndex.Mode m)) E.multiplier)
          (InfoGeometry.Canonical.KleinPinSpectralEquivariance.dimensionMultiplier
            (Fintype.card (InfoGeometry.Canonical.GradedPeirceModularIndex.Mode n)) O.multiplier))) =
      InfoGeometry.Canonical.KleinBerezinianCocycle.kleinClass
        (((InfoGeometry.Canonical.ArithmeticModularFredholmFamily.modularCLM m n H).index :
            InfoGeometry.Canonical.KleinBerezinianCocycle.F₂) *
          InfoGeometry.Canonical.KleinPinMultiplierComparison.defect E.multiplier)) ∧
    (∀ ρ : ℂ, riemannZeta ρ = 0 →
      (¬ ∃ k : ℕ, ρ = -2 * ((k : ℂ) + 1)) → ρ ≠ 1 →
      ρ.re = 1 / 2 ∧
        InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.criticalMirror ρ = ρ ∧
        (∀ k : ℝ, (2 * ρ.re - 1) / ((1 / 2 - ρ.re) ^ 2 + (k - ρ.im) ^ 2) = 0) ∧
        (∀ x : ℝ, 1 < x →
          max (x ^ ρ.re)
            (x ^ (InfoGeometry.Arithmetic.GaloisGroupsAndRiemannHypotheses.criticalMirror ρ).re) =
            Real.sqrt x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact InfoGeometry.Canonical.GradedPeirceModularIndex.modular_graded_index_pole m n H z hz0 hzH
  · exact InfoGeometry.Canonical.GradedPeirceModularIndex.modular_drazin_index m n H hH0
  · exact InfoGeometry.Canonical.KleinPinSpectralEquivariance.modular_ber_pin_index m n H E O hc
  · intro ρ hz htriv hs1
    exact InfoGeometry.Arithmetic.SpectralErlangenBerezinian.real_spectral_realization_collapses_mirror
      D hcorr hreal hz htriv hs1

end BerezinianDrazinModularKleinAndRH

section NonCommutativityWitnesses

/-- Concrete non-commuting witness in `Mat₂(ℂ)` (OpenGauss T16). -/
def bridgeMatCE1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℂ)` (OpenGauss T16). -/
def bridgeMatCE2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

theorem bridge_mat2C_noncomm_witness :
    bridgeMatCE1 * bridgeMatCE2 ≠ bridgeMatCE2 * bridgeMatCE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [bridgeMatCE1, bridgeMatCE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def bridgeMatRE1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- Concrete non-commuting witness in `Mat₂(ℝ)` (OpenGauss T16). -/
def bridgeMatRE2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

theorem bridge_mat2R_noncomm_witness :
    bridgeMatRE1 * bridgeMatRE2 ≠ bridgeMatRE2 * bridgeMatRE1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [bridgeMatRE1, bridgeMatRE2, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NonCommutativityWitnesses

end InfoGeometry.Arithmetic.GradedSpectralGaloisRiemannBridge
