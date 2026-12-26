/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeGibbsModularGeometry
import InfoGeometry.Canonical.GaloisSignedConvexMeasure
import InfoGeometry.Canonical.GaloisPrimeEcho

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.GaloisGibbsBerezinian
open PrimeGibbsModularGeometry ArithmeticLogarithmicDerivation FaithfulModularDrazin
open GaloisPrimeEcho GaloisSignedConvexMeasure GaloisInvariantSpectralMetric
open ToddBerezinianFamilyIndex
open InfoGeometry.Canonical.KleinCircleConnectionIndex
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.ArithmeticFamilyIndexDescent
open InfoGeometry.Canonical.KleinBerezinianCocycle
open CategoryTheory groupCohomology
open Matrix
open scoped BigOperators ComplexOrder

/-- Finite Frobenius trace susceptibility. The choice of Frobenius labels
and unramified prime powers is external to this construction. -/
def artinSusceptibility {G : Type*} [Group G] {d : ℕ} {I : Type*}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (S : Finset I)
    (p m : I → ℕ) (σ : I → G) (β : ℝ) : ℂ :=
  ∑ i ∈ S, (((m i : ℝ) * Real.log (p i : ℝ)^2 *
      Real.exp (-β * ((m i : ℝ) * Real.log (p i : ℝ)))) : ℝ) *
    artinFrobeniusEchoTrace ρ (σ i) (m i)

theorem artin_susceptibility_conjugacy {G : Type*} [Group G] {d : ℕ} {I : Type*}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (S : Finset I)
    (p m : I → ℕ) (σ γ : I → G) (β : ℝ) :
    artinSusceptibility ρ S p m (fun i => γ i * σ i * (γ i)⁻¹) β =
      artinSusceptibility ρ S p m σ β := by
  unfold artinSusceptibility
  apply Finset.sum_congr rfl
  intro i _
  rw [artinFrobeniusEchoTrace_conj_invariant]

/-- Galois invariant Gram channels use the positive susceptibility weights.
Their difference describes a signed character twist, not a positive state. -/
theorem galois_susceptibility_grams {G I : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (S : Finset I)
    (p m : I → ℕ) (σ : I → G) (β : ℝ) :
    (atomicFunctional S (fun i => (p i : ℝ)^(m i))
      (fun i => (m i : ℝ)*Real.log (p i : ℝ)^2)
      (fun i => positiveAtom (weylGaloisMetric ρ) (ρ (σ i ^ m i) : Matrix (Fin d) (Fin d) ℂ))
      (fun x => Real.exp (-β*Real.log x))).PosSemidef ∧
    (atomicFunctional S (fun i => (p i : ℝ)^(m i))
      (fun i => (m i : ℝ)*Real.log (p i : ℝ)^2)
      (fun i => negativeAtom (weylGaloisMetric ρ) (ρ (σ i ^ m i) : Matrix (Fin d) (Fin d) ℂ))
      (fun x => Real.exp (-β*Real.log x))).PosSemidef := by
  constructor <;> apply atomic_mellin_psd
  · intro i _; positivity
  · intro i _; exact (galois_atoms_positive ρ (σ i ^ m i)).1
  · intro i _; positivity
  · intro i _; exact (galois_atoms_positive ρ (σ i ^ m i)).2

variable {ι κ G : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- A genuine group action by energy-preserving permutations yields Gibbs
metric invariance, independent of the chosen Frobenius representative. -/
theorem galois_gibbs_metric [Group G] (act : G →* Equiv.Perm ι) (n : ι → ℕ)
    (hn : ∀ g i, n (act g i) = n i) (g : G) (β : ℝ) :
    susceptibility (fun i => n (act g i)) β = susceptibility n β := by
  congr 1
  funext i
  exact hn g i

theorem galois_relabelled_susceptibility [Group G] (act : G →* Equiv.Perm ι)
    (n : ι → ℕ) (g : G) (β : ℝ) :
    susceptibility (fun i => n (act g i)) β = susceptibility n β := by
  apply susceptibility_permutation n (fun i => n (act g i)) (act g).symm
  intro i
  simp

theorem graded_gibbs_transgression_zero (n : ι → ℕ) (m : κ → ℕ) (β : ℝ → ℝ) (t : ℝ) :
    spectralTransgression (fun u => gap (gibbs n (β u))) (fun u => gap (gibbs m (β u))) t = 0 := by
  unfold spectralTransgression
  rw [ModularExponentialTodd.spectral_todd_sub_bernoulli,
      ModularExponentialTodd.spectral_todd_sub_bernoulli]
  change (generator (gibbs n (β t))).trace - (generator (gibbs m (β t))).trace = 0
  rw [gibbs_gap_trace_zero, gibbs_gap_trace_zero, sub_self]

/-- A nontrivial seam model may carry a nonzero index even when its full
unweighted relative Gibbs modular trace transgression cancels. -/
def arithmeticToddPeriod {k : ℤ} (P : SeamProfile k) (n : ι → ℕ) (m : κ → ℕ) :
    PeriodTransgression P :=
  periodicToddTransgression P (fun ij : Mode ι => arithmeticEnergy n ij.2-arithmeticEnergy n ij.1)
    (fun ij : Mode κ => arithmeticEnergy m ij.2-arithmeticEnergy m ij.1)

theorem arithmetic_todd_period {k : ℤ} (P : SeamProfile k) (n : ι → ℕ) (m : κ → ℕ) :
    densityPeriod (arithmeticToddPeriod P n m) = coverIntegral P :=
  periodic_todd_index _ _ _

theorem arithmetic_pin_period {k : ℤ} (P : SeamProfile k) (n : ι → ℕ) (m : κ → ℕ) :
    H2π Coeff (nativePinSeam k) = 0 ↔
      ∃ z : ℤ, densityPeriod (arithmeticToddPeriod P n m) = 4*(z:ℝ) :=
  periodic_todd_pin_criterion _ _ _

end InfoGeometry.Canonical.GaloisGibbsBerezinian
