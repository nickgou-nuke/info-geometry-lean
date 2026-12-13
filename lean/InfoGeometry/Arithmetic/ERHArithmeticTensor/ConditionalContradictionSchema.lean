/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ERHArithmeticTensor.PrimeDivisibilityAndVandermonde
import InfoGeometry.Arithmetic.ERHArithmeticTensor.MaskingAndFilteredPowers
import InfoGeometry.Arithmetic.ERHArithmeticTensor.FinitePressureDuality
import InfoGeometry.Arithmetic.NumberFieldDedekindZetaEulerProduct
import InfoGeometry.Arithmetic.NumberFieldHeckeLFunction
import InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts
import InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction
import InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge
import InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds

/-!
# Conditional Contradiction Schema and Half-Plane Owner Compatibility

This module implements Milestone M3 for the ERH arithmetic-tensor formalization:

1. **Conditional contradiction schema (`[bucket_2_conditional]`)**:
   - `erh_conditional_slope_contradiction`: reduces incompatible asymptotic upper and lower
     affine bounds on a functional `H : ℝ → ℝ` (`κ_upper < κ_lower`) to `False` via
     `affine_pressure_gap_contradiction`.
   - `erh_conditional_dedekindZeta_grh_of_contradiction`: given an explicit conditional bridge
     from any off-line critical-strip zero of a meromorphic continuation of `dedekindZeta K`
     to an incompatible asymptotic pressure/excess tuple, concludes
     `GeneralizedRiemannHypothesisContracts.DedekindZetaZerosOnLine`.
   - `erh_conditional_hecke_grh_of_contradiction` and
     `erh_conditional_dedekind_of_hecke_grh`: same conditional schema for unitary
     `HeckeCharacter (𝓞 K) K`, concluding `HeckeLZerosOnLine` and deriving
     `DedekindZetaZerosOnLine` via `heckeLZerosOnLine_implies_dedekindZetaZerosOnLine`.
   - `erh_conditional_riemannHypothesis_of_contradiction`: separate conditional reduction for
     classical `_root_.RiemannHypothesis` via
     `RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing` and
     `riemannHypothesis_of_rightHalfPlane`.
2. **Kernel-verified half-plane & finite algebraic compatibility (`[kernel_verified]`)**:
   - `erh_existing_owners_halfPlane_compatibility`: unites the proved half-plane Euler product,
     von Mangoldt, product-formula, log-prime independence, Stepanov, Vandermonde,
     `2×2` hidden-dependence, one-time-pad, filtered-power, and tropical/smooth pressure
     theorems across existing `OLEAN_OK` owners and M1/M2 modules.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

open NumberField
open scoped BigOperators LSeries.notation

/-! ## 1. Conditional Contradiction Schema (`[bucket_2_conditional]`) -/

/-- `[bucket_2_conditional]`: Incompatible asymptotic affine upper and lower bounds on
`H : ℝ → ℝ` over `[β₀, ∞)` with `κ_upper < κ_lower` yield `False`. -/
theorem erh_conditional_slope_contradiction
    (H : ℝ → ℝ) (β₀ κ_upper C_upper κ_lower C_lower : ℝ)
    (h_upper : ∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper)
    (h_lower : ∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β)
    (h_excess : κ_upper < κ_lower) : False :=
  affine_pressure_gap_contradiction H β₀ κ_upper C_upper κ_lower C_lower
    h_upper h_lower h_excess

/-- `[bucket_2_conditional]`: Conditional specialization to Dedekind zeta GRH.
Given an explicit bridge from any off-line critical-strip zero of a meromorphic continuation
`f` of `NumberField.dedekindZeta K` (`K : Type`) to an asymptotic pressure/excess contradiction
tuple `(H, β₀, κ_upper, C_upper, κ_lower, C_lower)`, concludes `DedekindZetaZerosOnLine`. -/
theorem erh_conditional_dedekindZeta_grh_of_contradiction
    (h_bridge :
      ∀ (K : Type) [Field K] [NumberField K] (f : ℂ → ℂ),
        MeromorphicOn f Set.univ →
          (∀ s : ℂ, 1 < s.re → f s = dedekindZeta K s) →
            ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
              0 < meromorphicOrderAt f s →
              ∃ (H : ℝ → ℝ) (β₀ κ_upper C_upper κ_lower C_lower : ℝ),
                (∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper) ∧
                (∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β) ∧
                κ_upper < κ_lower) :
    InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.DedekindZetaZerosOnLine := by
  intro K _ _ f hf hEq s hs0 hs1 hord
  by_contra hne
  obtain ⟨H, β₀, κ_upper, C_upper, κ_lower, C_lower, h_upper, h_lower, h_excess⟩ :=
    h_bridge K f hf hEq s hs0 hs1 hne hord
  exact erh_conditional_slope_contradiction H β₀ κ_upper C_upper κ_lower C_lower
    h_upper h_lower h_excess

/-- `[bucket_2_conditional]`: Conditional specialization to unitary Hecke `L`-function GRH.
Given an explicit bridge from any off-line critical-strip zero of a meromorphic continuation
`f` of `χ.LSeries` for a unitary `HeckeCharacter (𝓞 K) K` (`K : Type`) to an asymptotic
pressure/excess contradiction tuple, concludes `HeckeLZerosOnLine`. -/
theorem erh_conditional_hecke_grh_of_contradiction
    (h_bridge :
      ∀ (K : Type) [Field K] [NumberField K]
        (χ : HeckeCharacter (𝓞 K) K),
        (∀ x, ‖χ x‖ = 1) →
          ∀ f : ℂ → ℂ, MeromorphicOn f Set.univ →
            (∀ s : ℂ, 1 < s.re → f s = χ.LSeries s) →
              ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
                0 < meromorphicOrderAt f s →
                ∃ (H : ℝ → ℝ) (β₀ κ_upper C_upper κ_lower C_lower : ℝ),
                  (∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper) ∧
                  (∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β) ∧
                  κ_upper < κ_lower) :
    InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.HeckeLZerosOnLine := by
  intro K _ _ χ hunit f hf hEq s hs0 hs1 hord
  by_contra hne
  obtain ⟨H, β₀, κ_upper, C_upper, κ_lower, C_lower, h_upper, h_lower, h_excess⟩ :=
    h_bridge K χ hunit f hf hEq s hs0 hs1 hne hord
  exact erh_conditional_slope_contradiction H β₀ κ_upper C_upper κ_lower C_lower
    h_upper h_lower h_excess

/-- `[bucket_2_conditional]`: Derives `DedekindZetaZerosOnLine` from the conditional unitary
Hecke `L`-function bridge via `heckeLZerosOnLine_implies_dedekindZetaZerosOnLine`. -/
theorem erh_conditional_dedekind_of_hecke_grh
    (h_bridge :
      ∀ (K : Type) [Field K] [NumberField K]
        (χ : HeckeCharacter (𝓞 K) K),
        (∀ x, ‖χ x‖ = 1) →
          ∀ f : ℂ → ℂ, MeromorphicOn f Set.univ →
            (∀ s : ℂ, 1 < s.re → f s = χ.LSeries s) →
              ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 →
                0 < meromorphicOrderAt f s →
                ∃ (H : ℝ → ℝ) (β₀ κ_upper C_upper κ_lower C_lower : ℝ),
                  (∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper) ∧
                  (∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β) ∧
                  κ_upper < κ_lower) :
    InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.DedekindZetaZerosOnLine :=
  InfoGeometry.Arithmetic.GeneralizedRiemannHypothesisContracts.heckeLZerosOnLine_implies_dedekindZetaZerosOnLine
    (erh_conditional_hecke_grh_of_contradiction h_bridge)

/-- `[bucket_2_conditional]`: Conditional reduction to classical `_root_.RiemannHypothesis`.
Given an explicit bridge from any right-half-plane zero `s : ℂ` (`1 / 2 < s.re`, `s ≠ 1`,
`riemannZeta s = 0`) to an asymptotic pressure/excess contradiction tuple, establishes
`RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing` and concludes
`_root_.RiemannHypothesis` via `RiemannHypothesisHalfPlaneReduction.riemannHypothesis_of_rightHalfPlane`. -/
theorem erh_conditional_riemannHypothesis_of_contradiction
    (h_bridge :
      ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s ≠ 1 → riemannZeta s = 0 →
        ∃ (H : ℝ → ℝ) (β₀ κ_upper C_upper κ_lower C_lower : ℝ),
          (∀ β, β₀ ≤ β → H β ≤ κ_upper * β + C_upper) ∧
          (∀ β, β₀ ≤ β → κ_lower * β + C_lower ≤ H β) ∧
          κ_upper < κ_lower) :
    _root_.RiemannHypothesis := by
  have hnv :
      InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing := by
    intro s hs_re hs1 hzero
    obtain ⟨H, β₀, κ_upper, C_upper, κ_lower, C_lower, h_upper, h_lower, h_excess⟩ :=
      h_bridge s hs_re hs1 hzero
    exact erh_conditional_slope_contradiction H β₀ κ_upper C_upper κ_lower C_lower
      h_upper h_lower h_excess
  exact
    InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.riemannHypothesis_of_rightHalfPlane
      hnv

/-! ## 2. Kernel-Verified Half-Plane & Finite Algebraic Compatibility -/

section HalfPlaneCompatibility

universe uF uR uι

/-- `[kernel_verified]`: Compatibility synthesis uniting the genuinely proved half-plane
Euler-product, von Mangoldt, rational product-formula, `ℚ`-linear independence, Stepanov,
Vandermonde, `2×2` hidden-dependence, one-time-pad, filtered-power, and tropical/smooth
pressure theorems across existing `OLEAN_OK` owners and M1/M2 modules. -/
theorem erh_existing_owners_halfPlane_compatibility :
    (∀ (F : Type uF) [Field F] [NumberField F] {s : ℂ}, 1 < s.re →
      HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
        (1 - (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (dedekindZeta F s)) ∧
    (∀ (F : Type uF) [Field F] [NumberField F] (χ : HeckeCharacter (𝓞 F) F)
      {s : ℂ}, 1 < s.re →
      (∀ v, χ.IsUnramifiedAt v → ‖χ.localValue v‖ ≤ 1) →
      HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) ↦
        χ.eulerFactor v s) (χ.LSeries s)) ∧
    (∀ (F : Type uF) [Field F] [NumberField F] {s : ℂ}, 1 < s.re →
      (1 : HeckeCharacter (𝓞 F) F).LSeries s = dedekindZeta F s) ∧
    (∀ {s : ℂ}, 1 < s.re →
      L ↗ArithmeticFunction.vonMangoldt s =
        InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative s) ∧
    (∀ {q : ℚ}, q ≠ 0 → ∀ (S : Finset Nat.Primes),
      (∀ p : Nat.Primes, p ∉ S →
        padicValNat p.1 q.num.natAbs = 0 ∧ padicValNat p.1 q.den = 0) →
      Real.log |(q : ℝ)| +
        ∑ p ∈ S, (((padicValNat p.1 q.den : ℤ) - (padicValNat p.1 q.num.natAbs : ℤ) : ℤ) : ℝ) *
          Real.log (p.1 : ℝ) = 0) ∧
    (∀ (S : Finset Nat.Primes) (c : Nat.Primes → ℚ),
      ∑ p ∈ S, (c p : ℝ) * Real.log (p.1 : ℝ) = 0 → ∀ p ∈ S, c p = 0) ∧
    (∀ {Δ : ℤ}, Δ ≠ 0 → ∀ (S : Finset Nat.Primes) (m : Nat.Primes → ℕ),
      (∀ p ∈ S, (p.1 : ℤ) ^ m p ∣ Δ) →
      ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) ≤ Real.log (Δ.natAbs : ℝ)) ∧
    (∀ {n : ℕ} (W : Fin n → ℤ) (q : ℕ) [NeZero q],
      (q : ℤ) ^ (∑ c : ZMod q, (fiber W q c).card.choose 2) ∣
        InfoGeometry.Canonical.VandermondeExclusionBridge.FiniteVandermondeExclusionWitness.determinant W) ∧
    (∀ {R : Type uR} [CommRing R] (p : R),
      (hiddenDependenceMatrix p).det = p) ∧
    (∀ (q : ℕ) [NeZero q] (v : ZMod q) (A : Finset (ZMod q)),
      ((Finset.univ.filter (fun b : ZMod q => v - b ∈ A)).card : ℚ) / (q : ℚ) =
        (A.card : ℚ) / (q : ℚ)) ∧
    (∀ {R : Type uR} [CommRing R] (p : R),
      (filteredTwoFactorPoly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = p ^ 2) ∧
    (∀ {ι : Type uι} (s : Finset ι) (hs : s.Nonempty) (c a : ι → ℝ) (β : ℝ),
      tropicalPressure s hs c a β ≤ smoothPressure s c a β) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ s hs
    exact InfoGeometry.Arithmetic.NumberFieldDedekindZetaEulerProduct.dedekindZeta_hasProd F hs
  · intro F _ _ χ s hs hχ
    exact heckeLSeries_hasProd χ hs hχ
  · intro F _ _ s hs
    exact heckeLSeries_one_eq_dedekindZeta hs
  · intro s hs
    exact InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative hs
  · intro q hq S hS
    exact InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log hq S hS
  · intro S c hsum p hp
    exact InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds.log_primes_linearIndependent_rat S c hsum p hp
  · intro Δ hΔ S m hdvd
    exact stepanov_prime_log_bound hΔ S m hdvd
  · intro n W q _
    exact vandermonde_residue_fiber_multiplicity_dvd W q
  · intro R _ p
    exact hiddenDependenceMatrix_det p
  · intro q _ v A
    exact oneTimePad_uniform_prob q v A
  · intro R _ p
    exact filteredTwoFactorPoly_coeff_x2_y p
  · intro ι s hs c a β
    exact tropical_le_smoothPressure s hs c a β

end HalfPlaneCompatibility

end InfoGeometry.Arithmetic.ERHArithmeticTensor
