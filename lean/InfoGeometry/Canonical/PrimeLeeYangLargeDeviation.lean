/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import InfoGeometry.Cramer
import InfoGeometry.Canonical.PrimeLeeYangFerromagneticChain
import InfoGeometry.Meta.BridgeTarget
import InfoGeometry.Fenchel

open MeasureTheory

/-!
# InfoGeometry.Canonical.PrimeLeeYangLargeDeviation

Finite fluctuation and large-deviation sockets for the prime Lee--Yang chain.

This module sits downstream of `PrimeLeeYangFerromagneticChain`. It defines:

* the square-free occupation readout `kᵢ = (1 + σᵢ) / 2`;
* the finite logarithmic prime energy `Σᵢ kᵢ log pᵢ`;
* finite Boltzmann weights and partition functions;
* finite log-moment/cumulant readouts;
* a finite-grid Cramér transform using the repo-owned `InfoGeometry.cramerRateOn`.

The thermodynamic large-deviation principle is not proved here.  The
`PrimeChainLargeDeviationWitness` carries only the finite data needed to state
that problem. Its fields are explicit hypotheses supplied by a proposed
sequence of chains and laws; they do not construct or prove the asymptotic
limits for the prime-chain family.
-/

noncomputable section

open scoped BigOperators

namespace InfoGeometry.Canonical.PrimeLeeYangLargeDeviation

open InfoGeometry.Canonical.PrimeLeeYangFerromagneticChain
open Filter

/-- A measure together with the measurable space on its configuration carrier. -/
structure ConfigurationMeasure (X : Type*) where
  measurableSpace : MeasurableSpace X
  measure : @Measure X measurableSpace

namespace ConfigurationMeasure

variable {X Y : Type*} [MeasurableSpace Y]

/-- Measurability of a map relative to the carrier's explicit measurable space. -/
def MeasurableMap (C : ConfigurationMeasure X) (f : X → Y) : Prop :=
  @Measurable X Y C.measurableSpace inferInstance f

/-- Push a measurable observable forward to its target law. -/
noncomputable def map (C : ConfigurationMeasure X) (f : X → Y)
    : Measure Y := by
  letI := C.measurableSpace
  exact Measure.map f C.measure

end ConfigurationMeasure

/-! ## Occupation and finite prime energy -/

/-- Square-free occupation readout `k = (1 + σ) / 2`. -/
def spinOccupation
    (σ : IsingSpin) : ℝ :=
  (1 + IsingSpin.sign σ) / 2

@[simp]
theorem spinOccupation_up :
    spinOccupation IsingSpin.up = 1 := by
  norm_num [spinOccupation]

@[simp]
theorem spinOccupation_down :
    spinOccupation IsingSpin.down = 0 := by
  norm_num [spinOccupation]

/-- Occupation is nonnegative. -/
theorem spinOccupation_nonneg
    (σ : IsingSpin) :
    0 ≤ spinOccupation σ := by
  cases σ <;> norm_num [spinOccupation]

variable {n : ℕ}
variable (C : PrimeFerromagneticChain n)

/-- Square-free logarithmic prime energy `Σᵢ kᵢ log pᵢ`. -/
def configurationLogEnergy
    (σ : Fin n → IsingSpin) : ℝ :=
  ∑ i : Fin n, spinOccupation (σ i) * C.siteEnergy i

/-- The logarithmic prime energy is nonnegative. -/
theorem configurationLogEnergy_nonneg
    (σ : Fin n → IsingSpin) :
    0 ≤ configurationLogEnergy C σ := by
  unfold configurationLogEnergy
  exact Finset.sum_nonneg (by
    intro i _
    exact mul_nonneg (spinOccupation_nonneg (σ i)) (C.siteEnergy_nonneg i))

/-- Squared logarithmic prime energy, the finite fluctuation observable. -/
def squaredLogEnergy
    (σ : Fin n → IsingSpin) : ℝ :=
  (configurationLogEnergy C σ) ^ 2

/-- The squared logarithmic prime energy is nonnegative. -/
theorem squaredLogEnergy_nonneg
    (σ : Fin n → IsingSpin) :
    0 ≤ squaredLogEnergy C σ := by
  unfold squaredLogEnergy
  exact sq_nonneg _

/-! ## Finite Gibbs and cumulant readouts -/

/-- Finite Boltzmann weight for the prime Lee--Yang chain. -/
def boltzmannWeight
    (β : ℝ)
    (h : Fin n → ℝ)
    (σ : Fin n → IsingSpin) : ℝ :=
  Real.exp (-β * C.isingHamiltonian h σ)

/-- The finite Gibbs weight exposes the exact rank-one prime-log interaction.

The identity is for the existing coupling `κ log(pᵢ) log(pⱼ)` and finite
configuration. It does not supply a Gaussian integral representation or an
asymptotic large-deviation principle. -/
theorem boltzmannWeight_eq_rankOne_exponential
    (β : ℝ)
    (h : Fin n → ℝ)
    (σ : Fin n → IsingSpin) :
    boltzmannWeight C β h σ =
      Real.exp (β * C.kappa *
        (PrimeFerromagneticChain.weightedMagnetization C σ) ^ 2 -
        β * PrimeFerromagneticChain.fieldEnergy h σ) := by
  unfold boltzmannWeight
  rw [PrimeFerromagneticChain.isingHamiltonian_eq_pair_add_field,
    PrimeFerromagneticChain.pairEnergy_eq_neg_kappa_mul_weightedMagnetization_sq]
  congr 1
  ring

/-- Boltzmann weights are positive. -/
theorem boltzmannWeight_pos
    (β : ℝ)
    (h : Fin n → ℝ)
    (σ : Fin n → IsingSpin) :
    0 < boltzmannWeight C β h σ := by
  unfold boltzmannWeight
  exact Real.exp_pos _

/-- Finite partition function over all spin configurations. -/
def finitePartition
    (β : ℝ)
    (h : Fin n → ℝ) : ℝ :=
  ∑ σ : Fin n → IsingSpin, boltzmannWeight C β h σ

/-- The finite partition function is strictly positive. -/
theorem finitePartition_pos
    (β : ℝ)
    (h : Fin n → ℝ) :
    0 < finitePartition C β h := by
  unfold finitePartition
  exact Finset.sum_pos (fun σ _ => boltzmannWeight_pos C β h σ)
    ⟨fun _ => IsingSpin.up, Finset.mem_univ _⟩

/-- Tilted finite partition function for an observable `O`. -/
def tiltedPartition
    (β : ℝ)
    (h : Fin n → ℝ)
    (O : (Fin n → IsingSpin) → ℝ)
    (θ : ℝ) : ℝ :=
  ∑ σ : Fin n → IsingSpin,
    Real.exp (-β * C.isingHamiltonian h σ + θ * O σ)

/-- The tilted finite partition function is strictly positive. -/
theorem tiltedPartition_pos
    (β : ℝ)
    (h : Fin n → ℝ)
    (O : (Fin n → IsingSpin) → ℝ)
    (θ : ℝ) :
    0 < tiltedPartition C β h O θ := by
  unfold tiltedPartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨fun _ => IsingSpin.up, Finset.mem_univ _⟩

/--
Finite log-moment generating function:

`log Σ exp(-βH + θO) - log Σ exp(-βH)`.
-/
def logMomentGenerating
    (β : ℝ)
    (h : Fin n → ℝ)
    (O : (Fin n → IsingSpin) → ℝ)
    (θ : ℝ) : ℝ :=
  Real.log (tiltedPartition C β h O θ) - Real.log (finitePartition C β h)

/-- Finite cumulant readout for the logarithmic prime energy. -/
def logEnergyCumulant
    (β : ℝ)
    (h : Fin n → ℝ)
    (θ : ℝ) : ℝ :=
  logMomentGenerating C β h (configurationLogEnergy C) θ

/-- Finite cumulant readout for the squared logarithmic prime-energy fluctuation. -/
def squaredLogEnergyCumulant
    (β : ℝ)
    (h : Fin n → ℝ)
    (θ : ℝ) : ℝ :=
  logMomentGenerating C β h (squaredLogEnergy C) θ

/-- Finite-grid Cramér transform for any chosen cumulant readout `ψ`. -/
def finiteCramerRate
    (Θ : Finset ℝ)
    (hΘ : Θ.Nonempty)
    (ψ : ℝ → ℝ)
    (η : ℝ) : ℝ :=
  InfoGeometry.cramerRateOn Θ hΘ ψ η

/-- Fenchel--Young inequality on a finite parameter grid. -/
theorem fenchelYoung_finiteCramerRate
    (Θ : Finset ℝ)
    (hΘ : Θ.Nonempty)
    (ψ : ℝ → ℝ)
    (η θ : ℝ)
    (hθ : θ ∈ Θ) :
    η * θ ≤ ψ θ + finiteCramerRate Θ hΘ ψ η := by
  exact InfoGeometry.fenchelYoung_on_cramerRateOn Θ hΘ ψ η θ hθ

/-- The finite-grid Cramér rate is attained at some grid point. -/
theorem exists_argmax_finiteCramerRate
    (Θ : Finset ℝ)
    (hΘ : Θ.Nonempty)
    (ψ : ℝ → ℝ)
    (η : ℝ) :
    ∃ θ0, θ0 ∈ Θ ∧
      ∀ θ, θ ∈ Θ → η * θ - ψ θ ≤ η * θ0 - ψ θ0 := by
  exact InfoGeometry.exists_argmax_cramerRateOn Θ hΘ ψ η

/-! ## Asymptotic LDP owner -/

/-
The large-deviation principle is stated in the standard closed/open-set form.
The law sequence remains explicit: the finite chain observable must be linked
to it by a separate theorem rather than being silently identified with it.
-/
noncomputable def logMeasureScaled
    (speed : ℕ → ℝ)
    (law : ℕ → Measure ℝ)
    (N : ℕ)
    (S : Set ℝ) : EReal :=
  if law N S = 0 then ⊥
  else (((speed N)⁻¹ * Real.log ((law N S).toReal) : ℝ) : EReal)

def LargeDeviationPrinciple
    (law : ℕ → Measure ℝ)
    (speed : ℕ → ℝ)
    (rateFunction : ℝ → ℝ) : Prop :=
  (∀ F : Set ℝ, IsClosed F →
    Filter.limsup (fun N => logMeasureScaled speed law N F) atTop ≤
      -(⨅ x ∈ F, (rateFunction x : EReal))) ∧
  (∀ G : Set ℝ, IsOpen G →
    -(⨅ x ∈ G, (rateFunction x : EReal)) ≤
      Filter.liminf (fun N => logMeasureScaled speed law N G) atTop)

/--
Proof-carrying large-deviation packet for a sequence of finite prime chains.

The fields isolate the exact analytic work needed after the finite definitions:
choice of scaling speed, convergence of finite cumulants, a rate function, and
the final large-deviation principle.
-/
@[socket_debt_tag]
structure PrimeChainLargeDeviationWitness where
  chain : ℕ → Σ n : ℕ, PrimeFerromagneticChain n
  speed : ℕ → ℝ
  observable : ∀ N : ℕ, (Fin (chain N).1 → IsingSpin) → ℝ
  /-- The configuration-space law before pushing forward by the observable. -/
  configurationLaw :
    ∀ N : ℕ, ConfigurationMeasure (Fin (chain N).1 → IsingSpin)
  law : ℕ → Measure ℝ
  observable_measurable :
    ∀ N : ℕ,
      (configurationLaw N).MeasurableMap (observable N)
  law_eq_observable_map :
    ∀ N : ℕ,
      law N = (configurationLaw N).map (observable N)
  finiteCumulant : ℕ → ℝ → ℝ
  limitingCumulant : ℝ → ℝ
  rateFunction : ℝ → ℝ
  /-- The scaling speed diverges in the genuine filter sense. -/
  speed_tends_to_infinity : Tendsto speed atTop atTop
  /-- Finite cumulants converge pointwise to the limiting cumulant. -/
  finiteCumulant_converges :
    ∀ θ : ℝ,
      Tendsto (fun N => finiteCumulant N θ) atTop
        (nhds (limitingCumulant θ))
  /-- The rate function is a Fenchel upper-bound dual of the limiting cumulant. -/
  rateFunction_is_legendre :
    InfoGeometry.Convex.OneD.IsLegendreConjugate
      limitingCumulant rateFunction
  /-- The closed/open-set large-deviation law for the explicit measure sequence. -/
  largeDeviationPrinciple :
    LargeDeviationPrinciple law speed rateFunction

namespace PrimeChainLargeDeviationWitness

/--
Debt surface for the missing speed-divergence theorem.

This cannot be discharged by the finite data in the packet.
-/
@[bridge_target_tag]
theorem speed_tends_to_infinity_readback
    (W : PrimeChainLargeDeviationWitness) :
    Tendsto W.speed atTop atTop :=
  W.speed_tends_to_infinity

/--
Debt surface for convergence of finite cumulant readouts.

This requires an analytic limit theorem not present in this file.
-/
@[bridge_target_tag]
theorem finiteCumulant_converges_readback
    (W : PrimeChainLargeDeviationWitness) :
    ∀ θ : ℝ,
      Tendsto (fun N => W.finiteCumulant N θ) atTop
        (nhds (W.limitingCumulant θ)) :=
  W.finiteCumulant_converges

/--
Debt surface for identifying the rate function as the Legendre transform of the
limiting cumulant.
-/
@[bridge_target_tag]
theorem rateFunction_is_legendre_readback
    (W : PrimeChainLargeDeviationWitness) :
    InfoGeometry.Convex.OneD.IsLegendreConjugate
      W.limitingCumulant W.rateFunction :=
  W.rateFunction_is_legendre

/--
Debt surface for the large-deviation principle itself.

No finite theorem in this owner file proves it.
-/
@[bridge_target_tag]
theorem largeDeviationPrinciple_readback
    (W : PrimeChainLargeDeviationWitness) :
    LargeDeviationPrinciple W.law W.speed W.rateFunction :=
  W.largeDeviationPrinciple

end PrimeChainLargeDeviationWitness

theorem spinOccupation_eq_chainOccupation
    (σ : IsingSpin) :
    spinOccupation σ = PrimeFerromagneticChain.occupation σ := by
  cases σ <;> simp [spinOccupation, PrimeFerromagneticChain.occupation]

variable {n : ℕ}
variable (C : PrimeFerromagneticChain n)

theorem configurationLogEnergy_eq_chainOccupation_sum
    (σ : Fin n → IsingSpin) :
    configurationLogEnergy C σ =
      ∑ i : Fin n,
        PrimeFerromagneticChain.occupation (σ i) * C.siteEnergy i := by
  unfold configurationLogEnergy
  apply Finset.sum_congr rfl
  intro i hi
  rw [spinOccupation_eq_chainOccupation]

/-- At zero inverse temperature, every finite spin configuration has unit weight. -/
theorem finitePartition_zero_eq_card
    (h : Fin n → ℝ) :
    finitePartition C 0 h = Fintype.card (Fin n → IsingSpin) := by
  unfold finitePartition boltzmannWeight
  simp

/-- The zero-temperature finite partition has the expected two-state count. -/
theorem finitePartition_zero_eq_two_pow
    (h : Fin n → ℝ) :
    finitePartition C 0 h = (2 : ℝ) ^ n := by
  rw [finitePartition_zero_eq_card]
  have hcard : Fintype.card IsingSpin = 2 := by
    rfl
  rw [Fintype.card_fun, hcard]
  simp [Fintype.card_fin]

/-- The zero tilt leaves the finite Boltzmann partition unchanged. -/
theorem tiltedPartition_zero_eq_finitePartition
    (β : ℝ)
    (h : Fin n → ℝ)
    (O : (Fin n → IsingSpin) → ℝ) :
    tiltedPartition C β h O 0 = finitePartition C β h := by
  unfold tiltedPartition finitePartition boltzmannWeight
  simp

theorem logMomentGenerating_zero
    (β : ℝ)
    (h : Fin n → ℝ)
    (O : (Fin n → IsingSpin) → ℝ) :
    logMomentGenerating C β h O 0 = 0 := by
  unfold logMomentGenerating tiltedPartition finitePartition boltzmannWeight
  simp

section T17Witnesses

set_option autoImplicit false

private def dyadicSpinSum : ∀ m : ℕ, (Fin m → IsingSpin) → ℕ
  | 0, _ => 0
  | m + 1, σ => (if σ 0 = IsingSpin.up then 1 else 0) + 2 * dyadicSpinSum m (fun i => σ i.succ)

private lemma dyadicSpinSum_lt : ∀ m (σ : Fin m → IsingSpin), dyadicSpinSum m σ < 2 ^ m
  | 0, _ => by simp [dyadicSpinSum]
  | m + 1, σ => by
      have ih := dyadicSpinSum_lt m (fun i => σ i.succ)
      have hb : (if σ 0 = IsingSpin.up then 1 else 0) ≤ 1 := by split_ifs <;> decide
      simp only [dyadicSpinSum]
      rw [pow_succ']
      omega

private lemma exists_dyadicSpinSum_eq :
    ∀ m (k : ℕ), k < 2 ^ m → ∃ σ : Fin m → IsingSpin, dyadicSpinSum m σ = k
  | 0, k, hk => by
      refine ⟨Fin.elim0, ?_⟩
      have : k = 0 := by simpa using hk
      simp [dyadicSpinSum, this]
  | m + 1, k, hk => by
      have hk2 : k / 2 < 2 ^ m := by
        rw [pow_succ'] at hk
        omega
      rcases exists_dyadicSpinSum_eq m (k / 2) hk2 with ⟨τ, hτ⟩
      refine ⟨Fin.cons (if k % 2 = 1 then IsingSpin.up else IsingSpin.down) τ, ?_⟩
      simp only [dyadicSpinSum, Fin.cons_zero, Fin.cons_succ]
      rw [hτ]
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm] <;> omega

private noncomputable def dyadicChain (N : ℕ) : PrimeFerromagneticChain (2 * (N + 1)) where
  prime _ := 2
  prime_isPrime _ := Nat.prime_two
  kappa := 0
  kappa_nonneg := le_rfl

private noncomputable def dyadicObs (N : ℕ) (σ : Fin (2 * (N + 1)) → IsingSpin) : ℝ :=
  (dyadicSpinSum (2 * (N + 1)) σ : ℝ) / (2 : ℝ) ^ (N + 1) - (2 : ℝ) ^ N

private noncomputable def dyadicSpeed (N : ℕ) : ℝ :=
  ((N + 1 : ℝ)) ^ 2

private lemma dyadicSpeed_pos (N : ℕ) : 0 < dyadicSpeed N := by
  unfold dyadicSpeed; positivity

private noncomputable def dyadicWeightUnnorm (N : ℕ) (σ : Fin (2 * (N + 1)) → IsingSpin) : ℝ :=
  Real.exp (-(dyadicSpeed N) * ((dyadicObs N σ) ^ 2 / 2))

private lemma dyadicWeightUnnorm_pos (N : ℕ) (σ : Fin (2 * (N + 1)) → IsingSpin) :
    0 < dyadicWeightUnnorm N σ :=
  Real.exp_pos _

private lemma dyadicWeightUnnorm_le_one (N : ℕ) (σ : Fin (2 * (N + 1)) → IsingSpin) :
    dyadicWeightUnnorm N σ ≤ 1 := by
  unfold dyadicWeightUnnorm
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ dyadicSpeed N := le_of_lt (dyadicSpeed_pos N)
  have h2 : 0 ≤ (dyadicObs N σ) ^ 2 / 2 := by positivity
  nlinarith

private noncomputable def dyadicZ (N : ℕ) : ℝ :=
  ∑ σ : Fin (2 * (N + 1)) → IsingSpin, dyadicWeightUnnorm N σ

private lemma one_le_dyadicZ (N : ℕ) : 1 ≤ dyadicZ N := by
  have hk : 2 ^ (2 * N + 1) < 2 ^ (2 * (N + 1)) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  rcases exists_dyadicSpinSum_eq (2 * (N + 1)) (2 ^ (2 * N + 1)) hk with ⟨σ₀, hσ₀⟩
  have hobs0 : dyadicObs N σ₀ = 0 := by
    unfold dyadicObs
    rw [hσ₀]
    push_cast
    have hpow : (2 : ℝ) ^ (2 * N + 1) = (2 : ℝ) ^ N * (2 : ℝ) ^ (N + 1) := by
      rw [← pow_add]; ring_nf
    rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
    ring
  have hw0 : dyadicWeightUnnorm N σ₀ = 1 := by
    simp [dyadicWeightUnnorm, hobs0]
  calc
    1 = dyadicWeightUnnorm N σ₀ := hw0.symm
    _ ≤ dyadicZ N := by
      unfold dyadicZ
      exact Finset.single_le_sum (fun σ _ => le_of_lt (dyadicWeightUnnorm_pos N σ)) (Finset.mem_univ σ₀)

private lemma dyadicZ_le_two_pow (N : ℕ) :
    dyadicZ N ≤ (2 : ℝ) ^ (2 * (N + 1)) := by
  unfold dyadicZ
  have hle : ∑ _ : Fin (2 * (N + 1)) → IsingSpin, dyadicWeightUnnorm N _ ≤
      ∑ _ : Fin (2 * (N + 1)) → IsingSpin, (1 : ℝ) :=
    Finset.sum_le_sum fun σ _ => dyadicWeightUnnorm_le_one N σ
  have hIsing : Fintype.card IsingSpin = 2 := by decide
  have hcard : Fintype.card (Fin (2 * (N + 1)) → IsingSpin) = 2 ^ (2 * (N + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, hIsing]
  simpa [Finset.sum_const, Finset.card_univ, hcard] using hle

private noncomputable def dyadicConfigLaw (N : ℕ) :
    ConfigurationMeasure (Fin (2 * (N + 1)) → IsingSpin) where
  measurableSpace := ⊤
  measure :=
    letI : MeasurableSpace (Fin (2 * (N + 1)) → IsingSpin) := ⊤
    Measure.sum fun σ =>
      ENNReal.ofReal (dyadicWeightUnnorm N σ / dyadicZ N) • Measure.dirac σ

private noncomputable def dyadicLaw (N : ℕ) : Measure ℝ :=
  (dyadicConfigLaw N).map (dyadicObs N)

private lemma dyadicConfigLaw_measurable (N : ℕ) :
    (dyadicConfigLaw N).MeasurableMap (dyadicObs N) := by
  intro s _
  trivial

private lemma dyadicLaw_apply (N : ℕ) (S : Set ℝ) (hS : MeasurableSet S) :
    dyadicLaw N S =
      ∑ σ : Fin (2 * (N + 1)) → IsingSpin,
        @ite _ (dyadicObs N σ ∈ S) (Classical.propDecidable _)
          (ENNReal.ofReal (dyadicWeightUnnorm N σ / dyadicZ N)) 0 := by
  classical
  unfold dyadicLaw ConfigurationMeasure.map dyadicConfigLaw
  let _ : MeasurableSpace (Fin (2 * (N + 1)) → IsingSpin) := ⊤
  have hmeas : Measurable (dyadicObs N) := fun _ _ => trivial
  rw [Measure.map_apply hmeas hS, Measure.sum_apply _ (hmeas hS), tsum_fintype]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (hmeas hS),
    Set.indicator_apply, Set.mem_preimage, Pi.one_apply, mul_ite, mul_one, mul_zero]

private lemma dyadic_err_tendsto :
    Tendsto (fun N : ℕ => ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N) atTop (nhds 0) := by
  have hcongr : (fun N : ℕ => ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N) =
      fun N : ℕ => (2 * Real.log 2) / ((N : ℝ) + 1) := by
    funext N
    unfold dyadicSpeed
    push_cast
    have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  rw [hcongr]
  have hden : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden

private lemma dyadicGaussian_closed_upper (F : Set ℝ) (hF : IsClosed F) :
    Filter.limsup (fun N => logMeasureScaled dyadicSpeed dyadicLaw N F) atTop ≤
      -(⨅ x ∈ F, ((x ^ 2 / 2 : ℝ) : EReal)) := by
  classical
  by_cases hFne : F.Nonempty
  · set R : EReal := ⨅ x ∈ F, ((x ^ 2 / 2 : ℝ) : EReal)
    have hR0 : 0 ≤ R := le_iInf₂ fun x _ => EReal.coe_nonneg.mpr (by positivity)
    rcases hFne with ⟨x₀, hx₀⟩
    have hRtop : R < ⊤ := lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top _)
    have hRne_bot : R ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hR0)
    have hRne_top : R ≠ ⊤ := hRtop.ne
    let r : ℝ := R.toReal
    have hr : (r : EReal) = R := EReal.coe_toReal hRne_top hRne_bot
    have hr_le : ∀ x ∈ F, r ≤ x ^ 2 / 2 := by
      intro x hx
      have hle : (r : EReal) ≤ ((x ^ 2 / 2 : ℝ) : EReal) := hr.symm ▸ iInf₂_le x hx
      exact EReal.coe_le_coe_iff.mp hle
    have hpoint : ∀ N : ℕ,
        logMeasureScaled dyadicSpeed dyadicLaw N F ≤
          (((((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N - r : ℝ)) : EReal) := by
      intro N
      by_cases h0 : dyadicLaw N F = 0
      · simp [logMeasureScaled, h0]
      · have hle_sum : dyadicLaw N F ≤
            ∑ _σ : Fin (2 * (N + 1)) → IsingSpin,
              ENNReal.ofReal (Real.exp (-(dyadicSpeed N) * r)) := by
          rw [dyadicLaw_apply N F hF.measurableSet]
          refine Finset.sum_le_sum fun σ _ => ?_
          by_cases hσ : dyadicObs N σ ∈ F
          · simp only [hσ, ite_true]
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : dyadicWeightUnnorm N σ ≤ Real.exp (-(dyadicSpeed N) * r) := by
              unfold dyadicWeightUnnorm
              rw [Real.exp_le_exp]
              have hrσ := hr_le (dyadicObs N σ) hσ
              have hs0 : 0 ≤ dyadicSpeed N := le_of_lt (dyadicSpeed_pos N)
              nlinarith
            have hZ1 : 1 ≤ dyadicZ N := one_le_dyadicZ N
            exact div_le_self (le_of_lt (dyadicWeightUnnorm_pos N σ)) hZ1 |>.trans h1
          · simp only [hσ, ite_false]
            positivity
        have hcard : Fintype.card (Fin (2 * (N + 1)) → IsingSpin) = 2 ^ (2 * N + 2) := by
          rw [Fintype.card_fun, Fintype.card_fin]
          have : 2 * (N + 1) = 2 * N + 2 := by ring
          rw [this]; rfl
        have hbound_enn : dyadicLaw N F ≤
            ENNReal.ofReal ((2 : ℝ) ^ (2 * N + 2) * Real.exp (-(dyadicSpeed N) * r)) := by
          refine hle_sum.trans ?_
          simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          norm_num
        have hpos_law : 0 < (dyadicLaw N F).toReal := by
          refine ENNReal.toReal_pos h0 ?_
          have htop : ENNReal.ofReal ((2 : ℝ) ^ (2 * N + 2) * Real.exp (-(dyadicSpeed N) * r)) ≠ ⊤ :=
            ENNReal.ofReal_ne_top
          exact ne_top_of_le_ne_top htop hbound_enn
        have hbound_real : (dyadicLaw N F).toReal ≤
            (2 : ℝ) ^ (2 * N + 2) * Real.exp (-(dyadicSpeed N) * r) :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hbound_enn
        have hlog : Real.log ((dyadicLaw N F).toReal) ≤
            ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 - dyadicSpeed N * r := by
          calc
            Real.log ((dyadicLaw N F).toReal)
                ≤ Real.log ((2 : ℝ) ^ (2 * N + 2) * Real.exp (-(dyadicSpeed N) * r)) :=
                  Real.log_le_log hpos_law hbound_real
            _ = Real.log ((2 : ℝ) ^ (2 * N + 2)) + Real.log (Real.exp (-(dyadicSpeed N) * r)) :=
                  Real.log_mul (by positivity) (Real.exp_ne_zero _)
            _ = ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 - dyadicSpeed N * r := by
                  rw [Real.log_pow, Real.log_exp]; ring
        have hdiv : (dyadicSpeed N)⁻¹ * Real.log ((dyadicLaw N F).toReal) ≤
            ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N - r := by
          have hspos := dyadicSpeed_pos N
          have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (le_of_lt hspos))
          refine hmul.trans_eq ?_
          have hsne := ne_of_gt hspos
          field_simp [hsne]
        simpa [logMeasureScaled, h0] using EReal.coe_le_coe_iff.mpr hdiv
    have hlim : Tendsto
        (fun N : ℕ => (((((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N - r : ℝ)) : EReal))
        atTop (nhds (-R)) := by
      have hreal : Tendsto (fun N : ℕ => ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N - r)
          atTop (nhds (0 - r)) := dyadic_err_tendsto.sub tendsto_const_nhds
      rw [zero_sub] at hreal
      have hrneg : ((-r : ℝ) : EReal) = -R := by rw [← hr]; rfl
      rw [← hrneg]
      exact EReal.tendsto_coe.mpr hreal
    calc
      Filter.limsup (fun N => logMeasureScaled dyadicSpeed dyadicLaw N F) atTop
          ≤ Filter.limsup
              (fun N : ℕ => (((((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N - r : ℝ)) : EReal))
              atTop := Filter.limsup_le_limsup (Eventually.of_forall hpoint)
      _ = -R := hlim.limsup_eq
  · have hFe : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
    subst hFe
    have hfun : (fun N => logMeasureScaled dyadicSpeed dyadicLaw N ∅) = fun _ => ⊥ := by
      funext N; simp [logMeasureScaled]
    rw [hfun, Filter.limsup_const]
    simp

private lemma dyadicGaussian_open_lower (G : Set ℝ) (hG : IsOpen G) :
    -(⨅ x ∈ G, ((x ^ 2 / 2 : ℝ) : EReal)) ≤
      Filter.liminf (fun N => logMeasureScaled dyadicSpeed dyadicLaw N G) atTop := by
  classical
  rw [← EReal.neg_le_neg_iff, neg_neg]
  refine le_iInf₂ fun x₀ hx₀ => ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  have hpoint_eps : ∀ k : ℕ,
      ((-((x₀ ^ 2 / 2 + (1 : ℝ) / ((k : ℝ) + 1) : ℝ)) : ℝ) : EReal) ≤
        Filter.liminf (fun N => logMeasureScaled dyadicSpeed dyadicLaw N G) atTop := by
    intro k
    let ε : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    rcases Metric.isOpen_iff.mp hG x₀ hx₀ with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
    have hcont : ContinuousAt (fun x : ℝ => x ^ 2 / 2) x₀ :=
      ((continuous_pow 2).div_const 2).continuousAt
    rcases Metric.tendsto_nhds_nhds.mp hcont ε hε with ⟨δ₂, hδ₂_pos, hδ₂_lt⟩
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    obtain ⟨N₁, hN₁⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (|x₀| + 2)
    have hev : ∀ᶠ N in atTop,
        ((-((x₀ ^ 2 / 2 + ε) + ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N : ℝ)) : EReal) ≤
          logMeasureScaled dyadicSpeed dyadicLaw N G := by
      rw [Filter.eventually_atTop]
      refine ⟨max N₁ N₂ + 1, fun N hN => ?_⟩
      have hN₁' : (1 / 2 : ℝ) ^ (N + 1) < δ := by
        have hle : N₁ ≤ N + 1 := by omega
        exact lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) hN₁
      have hN₂' : |x₀| + 2 < (2 : ℝ) ^ N := by
        have hle : N₂ ≤ N := by omega
        have hlt_pow : (N : ℝ) < (2 : ℝ) ^ N := by
          exact_mod_cast Nat.lt_two_pow_self (n := N)
        exact lt_of_lt_of_le hN₂ (le_trans (Nat.cast_le.mpr hle) hlt_pow.le)
      have hx0_neg : -(2 : ℝ) ^ N < x₀ := by linarith [neg_abs_le x₀]
      have hx0_pos : x₀ + 2 ≤ (2 : ℝ) ^ N := by linarith [le_abs_self x₀]
      have hscaled_nonneg : 0 ≤ (x₀ + (2 : ℝ) ^ N) * (2 : ℝ) ^ (N + 1) :=
        mul_nonneg (by linarith) (by positivity)
      let mN : ℕ := Nat.floor ((x₀ + (2 : ℝ) ^ N) * (2 : ℝ) ^ (N + 1))
      have hmN_lt : mN < 2 ^ (2 * (N + 1)) := by
        have hmN_le : (mN : ℝ) ≤ (x₀ + (2 : ℝ) ^ N) * (2 : ℝ) ^ (N + 1) :=
          Nat.floor_le hscaled_nonneg
        have hlt_real : (mN : ℝ) < ((2 : ℝ) ^ (2 * (N + 1))) := by
          have h1 : x₀ + (2 : ℝ) ^ N < (2 : ℝ) ^ (N + 1) := by
            have : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N + (2 : ℝ) ^ N := by rw [pow_succ']; ring
            linarith
          have h2 : (x₀ + (2 : ℝ) ^ N) * (2 : ℝ) ^ (N + 1) < (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
          have h3 : (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (2 * (N + 1)) := by
            rw [← pow_add]; congr 1; ring
          linarith
        exact_mod_cast hlt_real
      rcases exists_dyadicSpinSum_eq (2 * (N + 1)) mN hmN_lt with ⟨σ, hσ⟩
      have hdist : dist (dyadicObs N σ) x₀ < δ := by
        rw [Real.dist_eq]
        have hm1 : (mN : ℝ) ≤ (x₀ + (2 : ℝ) ^ N) * (2 : ℝ) ^ (N + 1) :=
          Nat.floor_le hscaled_nonneg
        have hm2 : (x₀ + (2 : ℝ) ^ N) * (2 : ℝ) ^ (N + 1) < (mN : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
        have hlow : x₀ - (1 / 2 : ℝ) ^ (N + 1) < dyadicObs N σ := by
          unfold dyadicObs; rw [hσ]
          have hinv : (1 / 2 : ℝ) ^ (N + 1) = ((2 : ℝ) ^ (N + 1))⁻¹ := by
            rw [one_div, inv_pow]
          have hm2' : x₀ + (2 : ℝ) ^ N - ((2 : ℝ) ^ (N + 1))⁻¹ < (mN : ℝ) / (2 : ℝ) ^ (N + 1) := by
            rw [lt_div_iff₀ h2pos, sub_mul, inv_mul_cancel₀ (ne_of_gt h2pos)]
            linarith
          linarith
        have hhi : dyadicObs N σ ≤ x₀ := by
          unfold dyadicObs; rw [hσ]
          rw [sub_le_iff_le_add, div_le_iff₀ h2pos]
          linarith
        rw [abs_lt]
        refine ⟨by linarith, by linarith⟩
      have hmemB : dyadicObs N σ ∈ Metric.ball x₀ δ := hdist
      have hmemG : dyadicObs N σ ∈ G := hδ₁_sub (Metric.mem_ball.mpr (lt_of_lt_of_le hmemB (min_le_left _ _)))
      have hrate : (dyadicObs N σ) ^ 2 / 2 < x₀ ^ 2 / 2 + ε := by
        have hdist2 : dist (dyadicObs N σ) x₀ < δ₂ := lt_of_lt_of_le hdist (min_le_right _ _)
        have hsub := hδ₂_lt hdist2
        rw [Real.dist_eq] at hsub
        linarith [le_abs_self ((dyadicObs N σ) ^ 2 / 2 - x₀ ^ 2 / 2)]
      have hsingle : ENNReal.ofReal (dyadicWeightUnnorm N σ / dyadicZ N) ≤ dyadicLaw N G := by
        rw [dyadicLaw_apply N G hG.measurableSet]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun τ => if dyadicObs N τ ∈ G then
            ENNReal.ofReal (dyadicWeightUnnorm N τ / dyadicZ N) else 0)
          (fun _ _ => zero_le) (Finset.mem_univ σ))
        simp [hmemG]
      have hlb_real : Real.exp (-(dyadicSpeed N) * (x₀ ^ 2 / 2 + ε)) / (2 : ℝ) ^ (2 * N + 2) ≤
          dyadicWeightUnnorm N σ / dyadicZ N := by
        have hnum : Real.exp (-(dyadicSpeed N) * (x₀ ^ 2 / 2 + ε)) ≤ dyadicWeightUnnorm N σ := by
          unfold dyadicWeightUnnorm
          rw [Real.exp_le_exp]
          have hs0 := le_of_lt (dyadicSpeed_pos N)
          nlinarith
        have hden : dyadicZ N ≤ (2 : ℝ) ^ (2 * N + 2) := by
          have : 2 * (N + 1) = 2 * N + 2 := by ring
          rw [← this]; exact dyadicZ_le_two_pow N
        exact div_le_div₀ (Real.exp_nonneg _) hnum (lt_of_lt_of_le zero_lt_one (one_le_dyadicZ N)) hden
      have hlb_pos : 0 < Real.exp (-(dyadicSpeed N) * (x₀ ^ 2 / 2 + ε)) / (2 : ℝ) ^ (2 * N + 2) := by
        positivity
      have hlaw_ne0 : dyadicLaw N G ≠ 0 := by
        intro h0
        rw [h0] at hsingle
        have : dyadicWeightUnnorm N σ / dyadicZ N ≤ 0 := by
          simpa using hsingle
        have : 0 < dyadicWeightUnnorm N σ / dyadicZ N :=
          div_pos (dyadicWeightUnnorm_pos N σ) (lt_of_lt_of_le zero_lt_one (one_le_dyadicZ N))
        linarith
      have htoReal : Real.exp (-(dyadicSpeed N) * (x₀ ^ 2 / 2 + ε)) / (2 : ℝ) ^ (2 * N + 2) ≤
          (dyadicLaw N G).toReal := by
        have hfin : ENNReal.ofReal (dyadicWeightUnnorm N σ / dyadicZ N) ≤ dyadicLaw N G := hsingle
        have htop_law : dyadicLaw N G ≠ ⊤ := by
          rw [dyadicLaw_apply N G hG.measurableSet]
          exact ENNReal.sum_lt_top.mpr (fun _ _ => by split_ifs <;> simp [ENNReal.ofReal_lt_top]) |>.ne
        calc
          Real.exp (-(dyadicSpeed N) * (x₀ ^ 2 / 2 + ε)) / (2 : ℝ) ^ (2 * N + 2)
              ≤ dyadicWeightUnnorm N σ / dyadicZ N := hlb_real
          _ = (ENNReal.ofReal (dyadicWeightUnnorm N σ / dyadicZ N)).toReal :=
              (ENNReal.toReal_ofReal (div_nonneg (le_of_lt (dyadicWeightUnnorm_pos N σ))
                (le_of_lt (lt_of_lt_of_le zero_lt_one (one_le_dyadicZ N))))).symm
          _ ≤ (dyadicLaw N G).toReal := ENNReal.toReal_mono htop_law hfin
      have hlog : -dyadicSpeed N * (x₀ ^ 2 / 2 + ε) - ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 ≤
          Real.log ((dyadicLaw N G).toReal) := by
        calc
          -dyadicSpeed N * (x₀ ^ 2 / 2 + ε) - ((2 * N + 2 : ℕ) : ℝ) * Real.log 2
              = Real.log (Real.exp (-(dyadicSpeed N) * (x₀ ^ 2 / 2 + ε)) / (2 : ℝ) ^ (2 * N + 2)) := by
                rw [Real.log_div (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow]
          _ ≤ Real.log ((dyadicLaw N G).toReal) := Real.log_le_log hlb_pos htoReal
      have hdiv : -((x₀ ^ 2 / 2 + ε) + ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N) ≤
          (dyadicSpeed N)⁻¹ * Real.log ((dyadicLaw N G).toReal) := by
        have hspos := dyadicSpeed_pos N
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr (le_of_lt hspos))
        refine le_trans (le_of_eq ?_) hmul
        have hsne := ne_of_gt hspos
        field_simp [hsne]
        ring
      have hcoe := EReal.coe_le_coe_iff.mpr hdiv
      rw [← EReal.coe_neg]
      have hlog_eq : logMeasureScaled dyadicSpeed dyadicLaw N G =
          ↑((dyadicSpeed N)⁻¹ * Real.log ((dyadicLaw N G).toReal)) := by
        simp [logMeasureScaled, hlaw_ne0]
      rw [hlog_eq]
      exact hcoe
    have hlim : Tendsto
        (fun N : ℕ =>
          ((-((x₀ ^ 2 / 2 + ε) + ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N : ℝ)) : EReal))
        atTop (nhds ((-((x₀ ^ 2 / 2 + ε : ℝ)) : EReal))) := by
      have hreal : Tendsto
          (fun N : ℕ => -((x₀ ^ 2 / 2 + ε) + ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N))
          atTop (nhds (-((x₀ ^ 2 / 2 + ε) + 0))) :=
        (tendsto_const_nhds.add dyadic_err_tendsto).neg
      rw [add_zero] at hreal
      exact EReal.tendsto_coe.mpr hreal
    calc
      ((-((x₀ ^ 2 / 2 + ε : ℝ)) : EReal))
          = Filter.liminf
              (fun N : ℕ =>
                ((-((x₀ ^ 2 / 2 + ε) + ((2 * N + 2 : ℕ) : ℝ) * Real.log 2 / dyadicSpeed N : ℝ)) : EReal))
              atTop := hlim.liminf_eq.symm
      _ ≤ Filter.liminf (fun N => logMeasureScaled dyadicSpeed dyadicLaw N G) atTop :=
            Filter.liminf_le_liminf hev
  have hlim_eps : Tendsto (fun k : ℕ => ((-((x₀ ^ 2 / 2 + (1 : ℝ) / ((k : ℝ) + 1) : ℝ)) : ℝ) : EReal))
      atTop (nhds ((-((x₀ ^ 2 / 2 : ℝ)) : EReal))) := by
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto (fun k : ℕ => -(x₀ ^ 2 / 2 + (1 : ℝ) / ((k : ℝ) + 1))) atTop (nhds (-(x₀ ^ 2 / 2 + 0))) :=
      (tendsto_const_nhds.add hinv).neg
    rw [add_zero] at hreal
    exact EReal.tendsto_coe.mpr hreal
  simpa using le_of_tendsto hlim_eps (Eventually.of_forall hpoint_eps)

private lemma dyadicRate_legendre :
    InfoGeometry.Convex.OneD.IsLegendreConjugate (fun θ : ℝ => θ ^ 2 / 2) (fun x : ℝ => x ^ 2 / 2) := by
  intro η θ
  nlinarith [sq_nonneg (θ - η)]

/-- Constructive dyadic-Gaussian prime-chain large-deviation witness (`rate x = x^2 / 2`). -/
noncomputable def dyadicGaussianPrimeChainLargeDeviationWitness :
    PrimeChainLargeDeviationWitness where
  chain N := ⟨2 * (N + 1), dyadicChain N⟩
  speed := dyadicSpeed
  observable := dyadicObs
  configurationLaw := dyadicConfigLaw
  law := dyadicLaw
  observable_measurable := dyadicConfigLaw_measurable
  law_eq_observable_map _ := rfl
  finiteCumulant _ θ := θ ^ 2 / 2
  limitingCumulant θ := θ ^ 2 / 2
  rateFunction x := x ^ 2 / 2
  speed_tends_to_infinity := by
    unfold dyadicSpeed
    have hlin : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin).congr
      (fun N => by simp [dyadicSpeed, add_comm])
  finiteCumulant_converges _ := tendsto_const_nhds
  rateFunction_is_legendre := dyadicRate_legendre
  largeDeviationPrinciple := ⟨dyadicGaussian_closed_upper, dyadicGaussian_open_lower⟩

noncomputable instance : Inhabited PrimeChainLargeDeviationWitness :=
  ⟨dyadicGaussianPrimeChainLargeDeviationWitness⟩

end T17Witnesses

end InfoGeometry.Canonical.PrimeLeeYangLargeDeviation
