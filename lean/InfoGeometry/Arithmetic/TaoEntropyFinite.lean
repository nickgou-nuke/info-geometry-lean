/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Tactic
import InfoGeometry.Arithmetic.BostConnesSystem
import InfoGeometry.Arithmetic.TaoChowlaFiniteStage
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-!
# Finite Shannon entropy identities for the entropy-decrement argument

This file develops finite Shannon entropy identities and an abstract finite
decrement-selection lemma relevant to Tao's entropy decrement argument. It also
defines a reduced common-dilation Boolean block, its medium-prime residue law,
and the compatible finite-state constructions on Tao's logarithmic window.
Some new lemmas compare translated laws and concatenate blocks, but the
scale-dependent entropy decrement, the paper's complex-valued discretization,
the general affine reduction, and the asymptotic theorem remain open.
-/

namespace InfoGeometry.Arithmetic.TaoEntropyFinite

open scoped BigOperators
open Filter
open InfoGeometry.Arithmetic.BostConnesSystem

noncomputable section

/-- Shannon entropy of a finite nonnegative mass function (natural logarithms). -/
def shannonEntropy {α : Type*} [Fintype α] (mass : α → ℝ) : ℝ :=
  -∑ a, mass a * Real.log (mass a)

/-- Rewrite finite Shannon entropy using Mathlib's continuous `negMulLog`,
whose value at zero is defined to be zero. -/
theorem shannonEntropy_eq_sum_negMulLog {α : Type*} [Fintype α]
    (mass : α → ℝ) :
    shannonEntropy mass = ∑ a, Real.negMulLog (mass a) := by
  simp [shannonEntropy, Real.negMulLog, neg_mul]

/-- Finite Shannon entropy is invariant under a bijective recoding of the
alphabet. -/
theorem shannonEntropy_recode
    {α β : Type*} [Fintype α] [Fintype β]
    (mass : α → ℝ) (e : α ≃ β) :
    shannonEntropy (fun b => mass (e.symm b)) = shannonEntropy mass := by
  unfold shannonEntropy
  congr 1
  exact Equiv.sum_comp e.symm (fun a => mass a * Real.log (mass a))

/-- For two normalized finite laws, their common pointwise mass is one minus
their total-variation distance (with TV defined as half the `ℓ¹` distance).
This is the common-component identity used in the finite Fannes argument. -/
theorem sum_min_eq_one_sub_half_l1
    {α : Type*} [Fintype α]
    (p q : α → ℝ)
    (hp_sum : ∑ a, p a = 1) (hq_sum : ∑ a, q a = 1) :
    (∑ a, min (p a) (q a)) = 1 - (∑ a, |p a - q a|) / 2 := by
  have hpoint (a : α) :
      min (p a) (q a) = (p a + q a - |p a - q a|) / 2 := by
    by_cases h : p a ≤ q a
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have hqp : q a < p a := lt_of_not_ge h
      rw [min_eq_right hqp.le, abs_of_nonneg (sub_nonneg.mpr hqp.le)]
      ring
  simp_rw [hpoint]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hp_sum, hq_sum]
  ring

/-- Total variation between normalized finite nonnegative laws lies in `[0,1]`. -/
theorem half_l1_mem_unitInterval
    {α : Type*} [Fintype α]
    (p q : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a) (hq_nonneg : ∀ a, 0 ≤ q a)
    (hp_sum : ∑ a, p a = 1) (hq_sum : ∑ a, q a = 1) :
    (∑ a, |p a - q a|) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hcommon := sum_min_eq_one_sub_half_l1 p q hp_sum hq_sum
  have hcommon_nonneg : 0 ≤ ∑ a, min (p a) (q a) :=
    Finset.sum_nonneg fun a _ => le_min (hp_nonneg a) (hq_nonneg a)
  constructor
  · positivity
  · linarith

/-- Shannon entropy is continuous on the full finite-dimensional real mass
space. Probability constraints are not needed for this identity: Mathlib's
`negMulLog` supplies the continuous extension at zero. -/
theorem continuous_shannonEntropy {α : Type*} [Fintype α] :
    Continuous (shannonEntropy (α := α)) := by
  change Continuous (fun mass : α → ℝ => shannonEntropy mass)
  rw [show (fun mass : α → ℝ => shannonEntropy mass) =
      fun mass => ∑ a, Real.negMulLog (mass a) from by
        funext mass
        exact shannonEntropy_eq_sum_negMulLog mass]
  exact continuous_finsetSum Finset.univ fun a _ =>
    Real.continuous_negMulLog.comp (continuous_apply a)

/-- Uniform continuity of the scalar entropy summand on the probability
interval, including the endpoint zero. -/
private theorem negMulLog_uniformContinuousOn_probabilityInterval :
    UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1) :=
  isCompact_Icc.uniformContinuousOn_of_continuous
    Real.continuous_negMulLog.continuousOn

/-- If two finite probability vectors approach one another in `ℓ¹`, their
Shannon entropies approach one another. The alphabet is fixed and finite; the
result makes no claim uniform in the alphabet size. -/
theorem tendsto_shannonEntropy_difference_of_l1
    {α : Type*} [Fintype α]
    (p q : ℝ → α → ℝ)
    (hp : ∀ᶠ x in atTop, ∀ a, p x a ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ᶠ x in atTop, ∀ a, q x a ∈ Set.Icc (0 : ℝ) 1)
    (hl1 : Tendsto (fun x => ∑ a, |p x a - q x a|) atTop (nhds 0)) :
    Tendsto (fun x => |shannonEntropy (p x) - shannonEntropy (q x)|)
      atTop (nhds 0) := by
  classical
  have hscalar (a : α) : Tendsto (fun x =>
      |Real.negMulLog (p x a) - Real.negMulLog (q x a)|) atTop (nhds 0) := by
    have hcoordinate : Tendsto (fun x => |p x a - q x a|) atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hl1
      · filter_upwards with x
        exact abs_nonneg _
      · filter_upwards with x
        exact Finset.single_le_sum
          (fun b _ => abs_nonneg (p x b - q x b))
          (Finset.mem_univ a)
    have hUC := uniformContinuousOn_iff_restrict.mp
      negMulLog_uniformContinuousOn_probabilityInterval
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hmap⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
    have hclose := Metric.tendsto_nhds.mp hcoordinate δ hδ
    filter_upwards [hp, hq, hclose] with x hpx hqx hdist
    let px : Set.Icc (0 : ℝ) 1 := ⟨p x a, hpx a⟩
    let qx : Set.Icc (0 : ℝ) 1 := ⟨q x a, hqx a⟩
    have hdist' : dist px qx < δ := by
      simpa [px, qx, Subtype.dist_eq, Real.dist_eq] using hdist
    have hout := hmap hdist'
    change |Real.negMulLog (p x a) - Real.negMulLog (q x a)| < ε at hout
    calc
      dist (|Real.negMulLog (p x a) - Real.negMulLog (q x a)|) 0 =
          |Real.negMulLog (p x a) - Real.negMulLog (q x a)| := by simp
      _ < ε := hout
  have hsum : Tendsto (fun x => ∑ a,
      |Real.negMulLog (p x a) - Real.negMulLog (q x a)|)
      atTop (nhds 0) := by
    have hzero : (∑ a : α, (0 : ℝ)) = 0 := by simp
    rw [← hzero]
    exact tendsto_finsetSum Finset.univ (fun a _ => hscalar a)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum
  · filter_upwards with x
    exact abs_nonneg _
  · filter_upwards with x
    have hrewrite : shannonEntropy (p x) - shannonEntropy (q x) =
        ∑ a, (Real.negMulLog (p x a) - Real.negMulLog (q x a)) := by
      rw [shannonEntropy_eq_sum_negMulLog, shannonEntropy_eq_sum_negMulLog,
        ← Finset.sum_sub_distrib]
    rw [hrewrite]
    exact Finset.abs_sum_le_sum_abs _ _

/-- The product mass function associated to independent finite mass functions. -/
def independentProductMass {α β : Type*} (p : α → ℝ) (q : β → ℝ) : α × β → ℝ :=
  fun ab => p ab.1 * q ab.2

/-- First-coordinate marginal of a finite joint mass function. -/
def firstMarginal {α β : Type*} [Fintype β] (p : α × β → ℝ) : α → ℝ :=
  fun a => ∑ b, p (a, b)

/-- Second-coordinate marginal of a finite joint mass function. -/
def secondMarginal {α β : Type*} [Fintype α] (p : α × β → ℝ) : β → ℝ :=
  fun b => ∑ a, p (a, b)

/-- Marginalization in the first coordinate contracts the finite `ℓ¹`
distance between joint real-valued arrays. -/
theorem firstMarginal_l1_le_joint_l1
    {α β : Type*} [Fintype α] [Fintype β]
    (p q : α × β → ℝ) :
    (∑ a, |firstMarginal p a - firstMarginal q a|) ≤
      ∑ ab, |p ab - q ab| := by
  calc
    (∑ a, |firstMarginal p a - firstMarginal q a|) =
        ∑ a, |∑ b, (p (a, b) - q (a, b))| := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [firstMarginal, Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, |p (a, b) - q (a, b)| := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ab, |p ab - q ab| := by
      rw [Fintype.sum_prod_type]

/-- Marginalization in the second coordinate also contracts finite `ℓ¹`
distance. -/
theorem secondMarginal_l1_le_joint_l1
    {α β : Type*} [Fintype α] [Fintype β]
    (p q : α × β → ℝ) :
    (∑ b, |secondMarginal p b - secondMarginal q b|) ≤
      ∑ ab, |p ab - q ab| := by
  calc
    (∑ b, |secondMarginal p b - secondMarginal q b|) =
        ∑ b, |∑ a, (p (a, b) - q (a, b))| := by
      apply Finset.sum_congr rfl
      intro b hb
      simp [secondMarginal, Finset.sum_sub_distrib]
    _ ≤ ∑ b, ∑ a, |p (a, b) - q (a, b)| := by
      apply Finset.sum_le_sum
      intro b hb
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ab, |p ab - q ab| := by
      rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- If joint laws converge in finite `ℓ¹`, then each marginal does too. -/
theorem tendsto_firstMarginal_l1_of_tendsto_joint_l1
    {α β : Type*} [Fintype α] [Fintype β]
    (p q : ℝ → α × β → ℝ)
    (hl1 : Tendsto (fun x => ∑ ab, |p x ab - q x ab|)
      atTop (nhds 0)) :
    Tendsto (fun x => ∑ a, |firstMarginal (p x) a - firstMarginal (q x) a|)
      atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hl1
  · filter_upwards with x
    exact Finset.sum_nonneg fun a _ => abs_nonneg _
  · filter_upwards with x
    exact firstMarginal_l1_le_joint_l1 (p x) (q x)

/-- The analogous convergence statement for the second marginal. -/
theorem tendsto_secondMarginal_l1_of_tendsto_joint_l1
    {α β : Type*} [Fintype α] [Fintype β]
    (p q : ℝ → α × β → ℝ)
    (hl1 : Tendsto (fun x => ∑ ab, |p x ab - q x ab|)
      atTop (nhds 0)) :
    Tendsto (fun x => ∑ b, |secondMarginal (p x) b - secondMarginal (q x) b|)
      atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hl1
  · filter_upwards with x
    exact Finset.sum_nonneg fun b _ => abs_nonneg _
  · filter_upwards with x
    exact secondMarginal_l1_le_joint_l1 (p x) (q x)

/-- Conditional entropy of the second coordinate given the first. -/
def conditionalEntropySecond {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) : ℝ :=
  -∑ ab, p ab * Real.log (p ab / firstMarginal p ab.1)

/-- Mutual information of the two coordinates of a finite joint mass. -/
def mutualInformation {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) : ℝ :=
  shannonEntropy (firstMarginal p) + shannonEntropy (secondMarginal p) -
    shannonEntropy p

/-- Mutual information of two finite joint laws is continuous under `ℓ¹`
convergence of the joint laws, provided the laws and both pairs of marginals
are probability vectors eventually. -/
theorem tendsto_mutualInformation_difference_of_l1
    {α β : Type*} [Fintype α] [Fintype β]
    (p q : ℝ → α × β → ℝ)
    (hp : ∀ᶠ x in atTop, ∀ z, p x z ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ᶠ x in atTop, ∀ z, q x z ∈ Set.Icc (0 : ℝ) 1)
    (hpFirst : ∀ᶠ x in atTop, ∀ a, firstMarginal (p x) a ∈ Set.Icc (0 : ℝ) 1)
    (hqFirst : ∀ᶠ x in atTop, ∀ a, firstMarginal (q x) a ∈ Set.Icc (0 : ℝ) 1)
    (hpSecond : ∀ᶠ x in atTop, ∀ b, secondMarginal (p x) b ∈ Set.Icc (0 : ℝ) 1)
    (hqSecond : ∀ᶠ x in atTop, ∀ b, secondMarginal (q x) b ∈ Set.Icc (0 : ℝ) 1)
    (hl1 : Tendsto (fun x => ∑ z, |p x z - q x z|) atTop (nhds 0)) :
    Tendsto (fun x => |mutualInformation (p x) - mutualInformation (q x)|)
      atTop (nhds 0) := by
  have hfirst := tendsto_shannonEntropy_difference_of_l1
    (fun x a => firstMarginal (p x) a)
    (fun x a => firstMarginal (q x) a)
    hpFirst hqFirst
    (tendsto_firstMarginal_l1_of_tendsto_joint_l1 p q hl1)
  have hsecond := tendsto_shannonEntropy_difference_of_l1
    (fun x b => secondMarginal (p x) b)
    (fun x b => secondMarginal (q x) b)
    hpSecond hqSecond
    (tendsto_secondMarginal_l1_of_tendsto_joint_l1 p q hl1)
  have hjoint := tendsto_shannonEntropy_difference_of_l1 p q hp hq hl1
  have hsum : Tendsto (fun x =>
      |shannonEntropy (firstMarginal (p x)) -
        shannonEntropy (firstMarginal (q x))| +
      |shannonEntropy (secondMarginal (p x)) -
        shannonEntropy (secondMarginal (q x))| +
      |shannonEntropy (p x) - shannonEntropy (q x)|)
      atTop (nhds 0) := by
    simpa [add_assoc] using hfirst.add (hsecond.add hjoint)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum
  · filter_upwards with x
    exact abs_nonneg _
  · filter_upwards with x
    let d₁ := shannonEntropy (firstMarginal (p x)) -
      shannonEntropy (firstMarginal (q x))
    let d₂ := shannonEntropy (secondMarginal (p x)) -
      shannonEntropy (secondMarginal (q x))
    let d₃ := shannonEntropy (p x) - shannonEntropy (q x)
    have htriangle : |d₁ + d₂ - d₃| ≤ |d₁| + |d₂| + |d₃| := by
      calc
        |d₁ + d₂ - d₃| = |(d₁ + d₂) + -d₃| := by rw [sub_eq_add_neg]
        _ ≤ |d₁ + d₂| + |d₃| := by
          simpa [abs_neg] using abs_add_le (d₁ + d₂) (-d₃)
        _ ≤ |d₁| + |d₂| + |d₃| := by linarith [abs_add_le d₁ d₂]
    have hidentity : mutualInformation (p x) - mutualInformation (q x) =
        d₁ + d₂ - d₃ := by
      dsimp [d₁, d₂, d₃, mutualInformation]
      ring
    rw [hidentity]
    exact htriangle

/-- Empirical law of an observation on a nonempty finite sample set. -/
def empiricalDistribution {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) : α → ℝ :=
  fun a => ((samples.filter fun i => observation i = a).card : ℝ) /
    (samples.card : ℝ)

/-- Pushforward of finite nonnegative sample weights along an observation map. -/
def weightedDistribution {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (weight : ι → ℝ) : α → ℝ :=
  fun a => ∑ i ∈ samples, if observation i = a then weight i else 0

/-- Total mass of a finite weighted pushforward. Kept next to the carrier so
finite-law owners can use normalization without a forward reference. -/
theorem weightedDistribution_sum_eq_sum_weights_early
    {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (weight : ι → ℝ) :
    ∑ a, weightedDistribution samples observation weight a =
      ∑ i ∈ samples, weight i := by
  classical
  unfold weightedDistribution
  calc
    (∑ a, ∑ i ∈ samples, if observation i = a then weight i else 0) =
        ∑ i ∈ samples, ∑ a, if observation i = a then weight i else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ samples, weight i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp

/-- The first marginal of a weighted pair law is the law of its first
observation. -/
theorem weightedDistribution_firstMarginal_early
    {ι α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (samples : Finset ι) (first : ι → α) (second : ι → β)
    (weight : ι → ℝ) :
    firstMarginal
        (weightedDistribution samples (fun i => (first i, second i)) weight) =
      weightedDistribution samples first weight := by
  funext a
  unfold firstMarginal weightedDistribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : first i = a <;> simp [h]

/-- Contracting the last coordinate of a weighted triple law yields the
weighted law of its first two observations. -/
theorem weightedDistribution_contract_last_early
    {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (samples : Finset ι) (first : ι → γ) (middle : ι → α)
    (last : ι → β) (weight : ι → ℝ) :
    (fun ga : γ × α =>
      ∑ b : β, weightedDistribution samples
        (fun i => (first i, (middle i, last i))) weight
          (ga.1, (ga.2, b))) =
      weightedDistribution samples (fun i => (first i, middle i)) weight := by
  classical
  funext ga
  cases ga with
  | mk g a =>
    unfold weightedDistribution
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hfirst : first i = g
    · by_cases hmiddle : middle i = a
      · simp [hfirst, hmiddle, Prod.mk.injEq]
      · simp_all [Prod.mk.injEq]
    · simp_all [Prod.mk.injEq]

/-- The weighted empirical law has nonnegative masses when sample weights do. -/
theorem weightedDistribution_nonneg
    {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (weight : ι → ℝ)
    (hweight : ∀ i ∈ samples, 0 ≤ weight i) (a : α) :
    0 ≤ weightedDistribution samples observation weight a := by
  unfold weightedDistribution
  exact Finset.sum_nonneg fun i hi => by
    split_ifs
    · exact hweight i hi
    · exact le_rfl


/-- Rewrite a pushforward with reciprocal normalized weights as the normalized
weighted average of the target indicator. -/
theorem weightedDistribution_invWeight_eq_average
    {α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ℕ) (observation : ℕ → α) (normalizer : ℝ)
    (target : α) :
    weightedDistribution samples observation
        (fun n => (1 / (n : ℝ)) / normalizer) target =
      (∑ n ∈ samples,
        (if observation n = target then (1 : ℝ) else 0) / (n : ℝ)) /
        normalizer := by
  unfold weightedDistribution
  calc
    (∑ n ∈ samples,
        if observation n = target then (1 / (n : ℝ)) / normalizer else 0) =
      ∑ n ∈ samples,
        ((if observation n = target then (1 : ℝ) else 0) / (n : ℝ)) /
          normalizer := by
            apply Finset.sum_congr rfl
            intro n hn
            by_cases hobs : observation n = target <;> simp [hobs]
    _ = _ := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]

/-- Logarithmic mass of the positive integers up to `N`. -/
def liouvilleLogWindowMass (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ)

/-- Normalized logarithmic weight on positive integers up to `N`. -/
def liouvilleLogWeight (N n : ℕ) : ℝ :=
  (1 / (n : ℝ)) / liouvilleLogWindowMass N

/-- The `H`-coordinate Boolean block `(λ(n+1), …, λ(n+H))`, encoded as bits. -/
def liouvilleBooleanBlock (H : ℕ) (n : ℕ) : Fin H → Bool :=
  fun j => decide (liouville (n + j.val + 1) = -1)

/-- Auxiliary all-primes cutoff used for a nested ambient residue system. Tao's
medium-band variable is defined separately below. -/
def liouvillePrimesUpTo (H : ℕ) : Finset ℕ :=
  (Finset.range (H + 1)).filter Nat.Prime

/-- Product of all primes at most `H`. -/
def liouvillePrimeModulus (H : ℕ) : ℕ :=
  ∏ p ∈ liouvillePrimesUpTo H, p

/-- Tao's scale-dependent medium-prime set, with parameters displayed
explicitly. It consists of primes in `[ε²H/2, ε²H]`. -/
def taoMediumPrimes (epsilon : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (epsilon ^ 2 * H) + 1)).filter fun p =>
    Nat.Prime p ∧ (epsilon ^ 2 * H / 2 ≤ (p : ℝ))

/-- The modulus `P_H` used by Tao's graph variable. -/
def taoMediumPrimeModulus (epsilon : ℝ) (H : ℕ) : ℕ :=
  ∏ p ∈ taoMediumPrimes epsilon H, p

/-- The medium-prime modulus is positive, including when the band is empty. -/
theorem taoMediumPrimeModulus_pos (epsilon : ℝ) (H : ℕ) :
    0 < taoMediumPrimeModulus epsilon H := by
  unfold taoMediumPrimeModulus
  exact Finset.prod_pos fun p hp =>
    Nat.Prime.pos (Finset.mem_filter.mp hp).2.1

/-- The product of Tao's medium-prime band is at most the full primorial up
to its upper endpoint, hence at most `4^H` when `ε² ≤ 1`. This gives the
linear-in-`H` entropy budget for the residue variable without a prime number
theorem estimate. -/
theorem taoMediumPrimeModulus_le_four_pow (epsilon : ℝ) (H : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1) :
    taoMediumPrimeModulus epsilon H ≤ 4 ^ H := by
  let N := Nat.floor (epsilon ^ 2 * (H : ℝ))
  have hscale : epsilon ^ 2 * (H : ℝ) ≤ (H : ℝ) := by
    calc
      epsilon ^ 2 * (H : ℝ) ≤ 1 * (H : ℝ) :=
        mul_le_mul_of_nonneg_right hepsilon (Nat.cast_nonneg H)
      _ = (H : ℝ) := one_mul _
  have hNreal : (N : ℝ) ≤ (H : ℝ) := by
    dsimp [N]
    exact (Nat.floor_le (by positivity : 0 ≤ epsilon ^ 2 * (H : ℝ))).trans hscale
  have hN : N ≤ H := by exact_mod_cast hNreal
  have hsubset : taoMediumPrimes epsilon H ⊆ liouvillePrimesUpTo N := by
    intro p hp
    simp only [taoMediumPrimes, liouvillePrimesUpTo, Finset.mem_filter,
      Finset.mem_range] at hp ⊢
    rcases hp with ⟨hpRange, hpPrime, _⟩
    exact ⟨by dsimp [N] at hpRange ⊢; omega, hpPrime⟩
  have hprod : taoMediumPrimeModulus epsilon H ≤ liouvillePrimeModulus N := by
    unfold taoMediumPrimeModulus liouvillePrimeModulus
    refine Finset.prod_le_prod_of_subset_of_one_le hsubset ?_
    intro p hp _
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hptwo : 2 ≤ p := hpPrime.two_le
    omega
  have hprimorial : liouvillePrimeModulus N ≤ 4 ^ N := by
    change primorial N ≤ 4 ^ N
    exact primorial_le_four_pow N
  exact hprod.trans (hprimorial.trans (Nat.pow_le_pow_right (by decide) hN))

/-- Sharpen the medium-prime primorial estimate by retaining its actual
cutoff `⌊ε² H⌋`. No bound on `ε` is needed for this finite inclusion. -/
theorem taoMediumPrimeModulus_le_scaled_four_pow (epsilon : ℝ) (H : ℕ) :
    taoMediumPrimeModulus epsilon H ≤
      4 ^ Nat.floor (epsilon ^ 2 * (H : ℝ)) := by
  let N := Nat.floor (epsilon ^ 2 * (H : ℝ))
  have hsubset : taoMediumPrimes epsilon H ⊆ liouvillePrimesUpTo N := by
    intro p hp
    simp only [taoMediumPrimes, liouvillePrimesUpTo, Finset.mem_filter,
      Finset.mem_range] at hp ⊢
    rcases hp with ⟨hpRange, hpPrime, _⟩
    exact ⟨by dsimp [N] at hpRange ⊢; omega, hpPrime⟩
  have hprod : taoMediumPrimeModulus epsilon H ≤ liouvillePrimeModulus N := by
    unfold taoMediumPrimeModulus liouvillePrimeModulus
    refine Finset.prod_le_prod_of_subset_of_one_le hsubset ?_
    intro p hp _
    have hpPrime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hptwo : 2 ≤ p := hpPrime.two_le
    omega
  have hprimorial : liouvillePrimeModulus N ≤ 4 ^ N := by
    change primorial N ≤ 4 ^ N
    exact primorial_le_four_pow N
  simpa [N] using hprod.trans hprimorial

/-- Tao's residue variable for the medium-prime set at scale `H`. -/
def taoMediumPrimeResidue (epsilon : ℝ) (H n : ℕ) :
    Fin (taoMediumPrimeModulus epsilon H) :=
  ⟨n % taoMediumPrimeModulus epsilon H,
    Nat.mod_lt _ (Finset.prod_pos fun _p hp =>
      Nat.Prime.pos (Finset.mem_filter.mp hp).2.1)⟩

/-- Translation by `h` is a permutation of a finite cyclic residue space.
Using `ZMod` makes the inverse translation part of the equivalence rather
than an informal appeal to modular arithmetic. -/
noncomputable def finResidueTranslationEquiv (m h : ℕ) (hm : 0 < m) :
    Fin m ≃ Fin m := by
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact ((ZMod.finEquiv m).toEquiv).trans
    ((Equiv.addRight (h : ZMod m)).trans (ZMod.finEquiv m).toEquiv.symm)

/-- The cyclic translation equivalence acts by addition modulo `m` on the
canonical natural-number residue representatives. -/
theorem finResidueTranslationEquiv_apply (m h : ℕ) (hm : 0 < m)
    (r : Fin m) :
    finResidueTranslationEquiv m h hm r =
      ⟨(r.val + h) % m, Nat.mod_lt _ hm⟩ := by
  cases m with
  | zero => omega
  | succ m =>
      change r + (⟨h % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩ : Fin (m + 1)) =
        ⟨(r.val + h) % (m + 1), Nat.mod_lt _ (Nat.zero_lt_succ m)⟩
      apply Fin.ext
      simp [Fin.add_def, Nat.add_mod]

/-- Translating the sample index translates Tao's medium-prime residue by
the same amount modulo the band modulus. This is the finite residue identity
needed to transport the conditioning variable under a block shift. -/
theorem taoMediumPrimeResidue_add (epsilon : ℝ) (H n h : ℕ) :
    taoMediumPrimeResidue epsilon H (n + h) =
      ⟨((taoMediumPrimeResidue epsilon H n).val + h) %
          taoMediumPrimeModulus epsilon H,
        Nat.mod_lt _ (taoMediumPrimeModulus_pos epsilon H)⟩ := by
  apply Fin.ext
  simp [taoMediumPrimeResidue, Nat.add_mod]

/-- The medium-prime residue after translating `n` is related to the original
residue by a genuine permutation, so conditioning on either residue variable
contains exactly the same information. -/
theorem taoMediumPrimeResidue_add_eq_translation (epsilon : ℝ) (H n h : ℕ) :
    taoMediumPrimeResidue epsilon H (n + h) =
      finResidueTranslationEquiv (taoMediumPrimeModulus epsilon H) h
        (taoMediumPrimeModulus_pos epsilon H)
        (taoMediumPrimeResidue epsilon H n) := by
  rw [taoMediumPrimeResidue_add, finResidueTranslationEquiv_apply]

/-- Tao's actual logarithmic sample interval `x/ω(x) < n ≤ x`. -/
def taoLogWindowMass (x : ℝ) (omega : ℝ → ℝ) : ℝ :=
  ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega,
    1 / (n : ℝ)

/-- The normalized logarithmic law on Tao's finite interval. -/
def taoLogWindowWeight (x : ℝ) (omega : ℝ → ℝ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) / taoLogWindowMass x omega

/-- Normalized logarithmic law of the sign-encoded Liouville block and Tao's
medium-prime residue on the paper's sample window. This is a reduced finite
model: it does not encode Tao's ε²-grid discretization of complex-valued
`g_{i,ε²}` coordinates. -/
def taoSingleBlockJointDistribution (x : ℝ) (omega : ℝ → ℝ)
    (epsilon : ℝ) (H : ℕ) :
    (Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (liouvilleBooleanBlock H n, taoMediumPrimeResidue epsilon H n))
    (taoLogWindowWeight x omega)

/-- Two duplicate sign-encoded Liouville arrays for the reduced `g₁=g₂=λ`
common-dilation model. These are not Tao's ε²-grid discretized `X_H`. -/
def taoLiouvillePairBlock (a : ℕ+) (H n : ℕ) : Fin H → Bool × Bool :=
  fun j =>
    let m := a.val * n + j.val + 1
    (decide (liouville m = -1), decide (liouville m = -1))

/-- Split a finite pair-array of length `H₁ + H₂` into its prefix and tail. -/
def pairBlockSplitEquiv (H₁ H₂ : ℕ) :
    (Fin (H₁ + H₂) → Bool × Bool) ≃
      (Fin H₁ → Bool × Bool) × (Fin H₂ → Bool × Bool) where
  toFun block :=
    (fun i => block (Fin.castAdd H₂ i), fun j => block (Fin.natAdd H₁ j))
  invFun parts := Fin.append parts.1 parts.2
  left_inv block := Fin.append_castAdd_natAdd
  right_inv parts := by
    rcases parts with ⟨head, tail⟩
    apply Prod.ext
    · funext i
      simp [Fin.append_left]
    · funext j
      simp [Fin.append_right]

/-- Under a common dilation, splitting the length-`H₁+H₂` sign block gives
the prefix at `n` and the tail at `n+q` whenever `H₁ = a*q`. This is the
exact finite concatenation identity used before applying conditional entropy
subadditivity. -/
theorem taoLiouvillePairBlock_split
    (a : ℕ+) (H₁ H₂ n q : ℕ) (hH₁ : H₁ = a.val * q) :
    pairBlockSplitEquiv H₁ H₂
        (taoLiouvillePairBlock a (H₁ + H₂) n) =
      (taoLiouvillePairBlock a H₁ n,
        taoLiouvillePairBlock a H₂ (n + q)) := by
  apply Prod.ext
  · funext i
    simp [pairBlockSplitEquiv, taoLiouvillePairBlock]
  · funext j
    simp only [pairBlockSplitEquiv, Equiv.coe_fn_mk,
      taoLiouvillePairBlock, Fin.val_natAdd]
    have hindex : a.val * n + (H₁ + j.val) + 1 =
        a.val * (n + q) + j.val + 1 := by
      rw [hH₁]
      ring
    exact congrArg (fun m : ℕ =>
      (decide (liouville m = -1), decide (liouville m = -1))) hindex

/-- The paper's λ-specialized joint law with both coordinate arrays, the
medium-prime residue, and the actual logarithmic window. -/
def taoLiouvillePairJointDistribution (x : ℝ) (omega : ℝ → ℝ)
    (a : ℕ+) (epsilon : ℝ) (H : ℕ) :
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (taoLiouvillePairBlock a H n, taoMediumPrimeResidue epsilon H n))
    (taoLogWindowWeight x omega)

/-- The sign-block marginal of the actual finite joint law on Tao's
logarithmic window. -/
def taoLiouvillePairBlockDistribution (x : ℝ) (omega : ℝ → ℝ)
    (a : ℕ+) (epsilon : ℝ) (H : ℕ) : (Fin H → Bool × Bool) → ℝ :=
  firstMarginal (taoLiouvillePairJointDistribution x omega a epsilon H)

/-- The length-`H` block law after translating every sample index by `q`.
It uses the original logarithmic window and weights. -/
def taoLiouvillePairShiftedBlockDistribution (x : ℝ) (omega : ℝ → ℝ)
    (a : ℕ+) (H q : ℕ) : (Fin H → Bool × Bool) → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => taoLiouvillePairBlock a H (n + q)) (taoLogWindowWeight x omega)

/-- The block marginal of the joint law is exactly the logarithmically
weighted block law. -/
theorem taoLiouvillePairBlockDistribution_eq_weighted
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ) :
    taoLiouvillePairBlockDistribution x omega a epsilon H =
      weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a H) (taoLogWindowWeight x omega) := by
  unfold taoLiouvillePairBlockDistribution taoLiouvillePairJointDistribution
  exact weightedDistribution_firstMarginal_early
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (taoLiouvillePairBlock a H) (taoMediumPrimeResidue epsilon H)
    (taoLogWindowWeight x omega)

/-- Joint law of the same reduced finite state after translating every sample
index by the fixed amount `h`, while retaining the original window and
weights. -/
def taoLiouvillePairShiftedJointDistribution
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (taoLiouvillePairBlock a H (n + h),
      taoMediumPrimeResidue epsilon H (n + h)))
    (taoLogWindowWeight x omega)

/-- The actual logarithmically weighted triple law used in one conditioned
block split: the medium-prime residue, the length-`H` prefix, and the length-`H`
tail beginning at `n+q`. The sample window and normalizer are the original
Tao window throughout. -/
def taoLiouvillePairSplitJointDistribution
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ) :
    Fin (taoMediumPrimeModulus epsilon H) ×
      ((Fin H → Bool × Bool) × (Fin H → Bool × Bool)) → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (taoMediumPrimeResidue epsilon H n,
      (taoLiouvillePairBlock a H n, taoLiouvillePairBlock a H (n + q))))
    (taoLogWindowWeight x omega)

/-- The residue/prefix marginal used by the finite entropy decrement. -/
def taoLiouvillePairSplitPrefixLaw
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ) :
    Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) → ℝ :=
  fun ca =>
    ∑ b : Fin H → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon H q (ca.1, (ca.2, b))

/-- Contracting the tail coordinate gives the empirical law of the residue
and prefix observations. -/
theorem taoLiouvillePairSplitPrefixLaw_eq_weighted
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ) :
    taoLiouvillePairSplitPrefixLaw x omega a epsilon H q =
      weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega)
        (fun n => (taoMediumPrimeResidue epsilon H n,
          taoLiouvillePairBlock a H n)) (taoLogWindowWeight x omega) := by
  exact weightedDistribution_contract_last_early
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (taoMediumPrimeResidue epsilon H)
    (taoLiouvillePairBlock a H)
    (fun n => taoLiouvillePairBlock a H (n + q))
    (taoLogWindowWeight x omega)

/-- The fixed-residue split law for two possibly different block lengths.
The conditioning coordinate always remains the residue modulo the primorial
at `H`; `q` specifies the translation of the second block. This is the finite
law needed to iterate Tao's conditioned subadditivity argument without
changing the conditioning sigma-algebra as the prefix grows. -/
def taoLiouvillePairGeneralSplitJointDistribution
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ)
    (H H₁ H₂ q : ℕ) :
    Fin (taoMediumPrimeModulus epsilon H) ×
      ((Fin H₁ → Bool × Bool) × (Fin H₂ → Bool × Bool)) → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (taoMediumPrimeResidue epsilon H n,
      (taoLiouvillePairBlock a H₁ n, taoLiouvillePairBlock a H₂ (n + q))))
    (taoLogWindowWeight x omega)

/-- The translated block law is the first marginal of the translated joint
law with the medium-prime residue. -/
theorem taoLiouvillePairShiftedBlockDistribution_eq_firstMarginal
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    taoLiouvillePairShiftedBlockDistribution x omega a H h =
      firstMarginal (taoLiouvillePairShiftedJointDistribution
        x omega a epsilon H h) := by
  unfold taoLiouvillePairShiftedBlockDistribution
    taoLiouvillePairShiftedJointDistribution
  symm
  exact weightedDistribution_firstMarginal_early
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => taoLiouvillePairBlock a H (n + h))
    (fun n => taoMediumPrimeResidue epsilon H (n + h))
    (taoLogWindowWeight x omega)

/-- Members of Tao's prime band satisfy its stated real interval bounds. -/
theorem mem_taoMediumPrimes_bounds (epsilon : ℝ) (H p : ℕ)
    (hp : p ∈ taoMediumPrimes epsilon H) :
    (epsilon ^ 2 * H / 2 ≤ (p : ℝ)) ∧
      ((p : ℝ) ≤ epsilon ^ 2 * H) := by
  rcases Finset.mem_filter.mp hp with ⟨hpRange, hpFilter⟩
  rcases hpFilter with ⟨_, hpLower⟩
  constructor
  · exact hpLower
  · have hpNat : p ≤ Nat.floor (epsilon ^ 2 * H) := by
      have hlt := Finset.mem_range.mp hpRange
      omega
    have hpNatR : (p : ℝ) ≤ (Nat.floor (epsilon ^ 2 * H) : ℝ) := by
      exact_mod_cast hpNat
    exact le_trans hpNatR
      (Nat.floor_le (show 0 ≤ epsilon ^ 2 * (H : ℝ) by positivity))

/-- Tao's logarithmic window has positive normalizing mass whenever nonempty. -/
theorem taoLogWindowMass_pos (x : ℝ) (omega : ℝ → ℝ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    0 < taoLogWindowMass x omega := by
  unfold taoLogWindowMass
  apply Finset.sum_pos
  · intro n hn
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact one_div_pos.mpr hnreal
  · exact hwindow

/-- The normalized Tao logarithmic weights sum to one on the sample window. -/
theorem taoLogWindowWeight_sum_eq_one (x : ℝ) (omega : ℝ → ℝ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega, taoLogWindowWeight x omega n) = 1 := by
  have hmass := taoLogWindowMass_pos x omega hwindow
  unfold taoLogWindowWeight
  rw [← Finset.sum_div]
  rw [← taoLogWindowMass]
  exact div_self (ne_of_gt hmass)

/-- The finite prefix law is normalized on every nonempty Tao window. -/
theorem taoLiouvillePairSplitPrefixLaw_sum_eq_one
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    ∑ ca, taoLiouvillePairSplitPrefixLaw x omega a epsilon H q ca = 1 := by
  rw [taoLiouvillePairSplitPrefixLaw_eq_weighted,
    weightedDistribution_sum_eq_sum_weights_early]
  exact taoLogWindowWeight_sum_eq_one x omega hwindow

/-- Every atom of the finite prefix law is nonnegative. -/
theorem taoLiouvillePairSplitPrefixLaw_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (ca : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool)) :
    0 ≤ taoLiouvillePairSplitPrefixLaw x omega a epsilon H q ca := by
  rw [taoLiouvillePairSplitPrefixLaw_eq_weighted]
  apply weightedDistribution_nonneg
  intro n hn
  unfold taoLogWindowWeight
  have hnpos := (Finset.mem_filter.mp hn).2.1
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  exact div_nonneg (by positivity)
    (taoLogWindowMass_pos x omega hwindow).le

/-- The product of primes at most `H` is positive, including the empty-product case. -/
theorem liouvillePrimeModulus_pos (H : ℕ) : 0 < liouvillePrimeModulus H := by
  unfold liouvillePrimeModulus liouvillePrimesUpTo
  exact Finset.prod_pos fun p hp => Nat.Prime.pos (Finset.mem_filter.mp hp).2

/-- The residue of `n` modulo the product of primes at most `H`. -/
def liouvillePrimeResidue (H n : ℕ) : Fin (liouvillePrimeModulus H) :=
  ⟨n % liouvillePrimeModulus H,
    Nat.mod_lt _ (liouvillePrimeModulus_pos H)⟩

/-- Reduction of Tao's global residue modulo any prime coordinate at most `H`. -/
theorem liouvillePrimeResidue_mod_eq
    (H n p : ℕ) (hp : Nat.Prime p) (hpH : p ≤ H) :
    (liouvillePrimeResidue H n).val % p = n % p := by
  have hp_mem : p ∈ liouvillePrimesUpTo H := by
    simp [liouvillePrimesUpTo, hp, hpH]
  have hp_dvd : p ∣ liouvillePrimeModulus H :=
    Finset.dvd_prod_of_mem id hp_mem
  simp [liouvillePrimeResidue, Nat.mod_mod_of_dvd n hp_dvd]

/-- The auxiliary all-primes residue determines whether each prime `p≤H`
divides a shifted index `n+j`. This supplies residue information, but is not
the medium-band random-graph variable in Tao's argument. -/
theorem liouvillePrimeResidue_divisibility
    (H n p j : ℕ) (hp : Nat.Prime p) (hpH : p ≤ H) :
    p ∣ n + j ↔ p ∣ (liouvillePrimeResidue H n).val + j := by
  have hmod : (n + j) % p = ((liouvillePrimeResidue H n).val + j) % p := by
    rw [Nat.add_mod n j p, Nat.add_mod (liouvillePrimeResidue H n).val j p,
      liouvillePrimeResidue_mod_eq H n p hp hpH]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]

/-- The prime coordinates at a smaller cutoff are contained in those at a
larger cutoff. -/
theorem liouvillePrimesUpTo_subset (H K : ℕ) (hHK : H ≤ K) :
    liouvillePrimesUpTo H ⊆ liouvillePrimesUpTo K := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpRange, hpPrime⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr ?_, hpPrime⟩
  have hpH : p < H + 1 := Finset.mem_range.mp hpRange
  exact lt_of_lt_of_le hpH (Nat.succ_le_succ hHK)

/-- Divisibility of primorial cutoffs induces reduction of residue stages. -/
theorem liouvillePrimeModulus_dvd (H K : ℕ) (hHK : H ≤ K) :
    liouvillePrimeModulus H ∣ liouvillePrimeModulus K := by
  unfold liouvillePrimeModulus
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (liouvillePrimesUpTo_subset H K hHK)

/-- Restriction of a Boolean block to its first `H` coordinates. -/
def liouvilleBlockRestrict {H K : ℕ} (hHK : H ≤ K)
    (block : Fin K → Bool) : Fin H → Bool :=
  fun j => block (Fin.castLE hHK j)

/-- Reduction of a residue modulo the smaller primorial. -/
def liouvilleResidueReduce {H K : ℕ}
    (residue : Fin (liouvillePrimeModulus K)) :
    Fin (liouvillePrimeModulus H) :=
  ⟨residue.val % liouvillePrimeModulus H,
    Nat.mod_lt _ (liouvillePrimeModulus_pos H)⟩

/-- The block variables at two cutoffs agree under coordinate restriction. -/
theorem liouvilleBlockRestrict_observation_eq
    (H K n : ℕ) (hHK : H ≤ K) :
    liouvilleBlockRestrict hHK (liouvilleBooleanBlock K n) =
      liouvilleBooleanBlock H n := by
  funext j
  simp [liouvilleBlockRestrict, liouvilleBooleanBlock]

/-- The residue variables at two cutoffs agree under primorial reduction. -/
theorem liouvilleResidueReduce_observation_eq
    (H K n : ℕ) (hHK : H ≤ K) :
    liouvilleResidueReduce (liouvillePrimeResidue K n) =
      liouvillePrimeResidue H n := by
  apply Fin.ext
  simp only [liouvilleResidueReduce, liouvillePrimeResidue]
  exact Nat.mod_mod_of_dvd n (liouvillePrimeModulus_dvd H K hHK)

/-- Restriction map between the finite state spaces `(X_K,Y_K)` and `(X_H,Y_H)`. -/
def liouvilleStageRestrict {H K : ℕ} (hHK : H ≤ K)
    (state : (Fin K → Bool) × Fin (liouvillePrimeModulus K)) :
    (Fin H → Bool) × Fin (liouvillePrimeModulus H) :=
  (liouvilleBlockRestrict hHK state.1, liouvilleResidueReduce state.2)

/-- Restriction to the same cutoff is the identity map. -/
theorem liouvilleStageRestrict_refl {H : ℕ}
    (state : (Fin H → Bool) × Fin (liouvillePrimeModulus H)) :
    liouvilleStageRestrict (Nat.le_refl H) state = state := by
  apply Prod.ext
  · funext j
    simp [liouvilleStageRestrict, liouvilleBlockRestrict]
  · apply Fin.ext
    simp [liouvilleStageRestrict, liouvilleResidueReduce,
      Nat.mod_eq_of_lt state.2.isLt]

/-- Restricting the state at cutoff `K` recovers the state observed directly
at cutoff `H`. -/
theorem liouvilleStageRestrict_observation_eq
    (H K n : ℕ) (hHK : H ≤ K) :
    liouvilleStageRestrict hHK
      (liouvilleBooleanBlock K n, liouvillePrimeResidue K n) =
      (liouvilleBooleanBlock H n, liouvillePrimeResidue H n) := by
  apply Prod.ext
  · exact liouvilleBlockRestrict_observation_eq H K n hHK
  · exact liouvilleResidueReduce_observation_eq H K n hHK

/-- The finite state restrictions compose exactly across three cutoffs. -/
theorem liouvilleStageRestrict_comp
    {H K L : ℕ} (hHK : H ≤ K) (hKL : K ≤ L)
    (state : (Fin L → Bool) × Fin (liouvillePrimeModulus L)) :
    liouvilleStageRestrict hHK (liouvilleStageRestrict hKL state) =
      liouvilleStageRestrict (Nat.le_trans hHK hKL) state := by
  apply Prod.ext
  · funext j
    simp [liouvilleStageRestrict, liouvilleBlockRestrict]
  · apply Fin.ext
    simp only [liouvilleStageRestrict, liouvilleResidueReduce]
    exact Nat.mod_mod_of_dvd _ (liouvillePrimeModulus_dvd H K hHK)

/-- Decoding the Boolean block as signs recovers the exact Liouville block. -/
theorem liouvilleBooleanBlock_sign (H : ℕ) (n : ℕ) (j : Fin H) :
    (if liouvilleBooleanBlock H n j then (-1 : ℤ) else 1) =
      liouville (n + j.val + 1) := by
  have hsq : liouville (n + j.val + 1) * liouville (n + j.val + 1) = 1 :=
    liouville_sq (n + j.val + 1)
  have hsq' : liouville (n + j.val + 1) ^ 2 = 1 := by nlinarith
  rcases (sq_eq_one_iff.mp hsq') with hone | hneg
  · simp [liouvilleBooleanBlock, hone]
  · simp [liouvilleBooleanBlock, hneg]

/-- Decode either coordinate of Tao's λ-pair block. -/
theorem taoLiouvillePairBlock_sign
    (a : ℕ+) (H n : ℕ) (j : Fin H) :
    (if (taoLiouvillePairBlock a H n j).1 then (-1 : ℤ) else 1) =
        liouville (a.val * n + j.val + 1) ∧
      (if (taoLiouvillePairBlock a H n j).2 then (-1 : ℤ) else 1) =
        liouville (a.val * n + j.val + 1) := by
  have hsq :
      liouville (a.val * n + j.val + 1) *
        liouville (a.val * n + j.val + 1) = 1 :=
    liouville_sq (a.val * n + j.val + 1)
  have hsq' : liouville (a.val * n + j.val + 1) ^ 2 = 1 := by
    nlinarith
  rcases (sq_eq_one_iff.mp hsq') with hone | hneg
  · simp [taoLiouvillePairBlock, hone]
  · simp [taoLiouvillePairBlock, hneg]

/-- Logarithmically weighted distribution of Liouville blocks on `[1,N]`. -/
def liouvilleBlockDistribution (N H : ℕ) : (Fin H → Bool) → ℝ :=
  weightedDistribution (Finset.Icc 1 N) (liouvilleBooleanBlock H)
    (liouvilleLogWeight N)

/-- Auxiliary `[1,N]` joint law of the sign block and all-primes residue. This
is not Tao's medium-band law or his paper's discretized complex block. -/
def liouvilleBlockResidueJointDistribution (N H : ℕ) :
    (Fin H → Bool) × Fin (liouvillePrimeModulus H) → ℝ :=
  weightedDistribution (Finset.Icc 1 N)
    (fun n => (liouvilleBooleanBlock H n, liouvillePrimeResidue H n))
    (liouvilleLogWeight N)

/-- Summing a finite pushforward law recovers the total sample weight. -/
theorem weightedDistribution_sum_eq_sum_weights
    {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (weight : ι → ℝ) :
    ∑ a, weightedDistribution samples observation weight a =
      ∑ i ∈ samples, weight i := by
  classical
  unfold weightedDistribution
  calc
    (∑ a, ∑ i ∈ samples, if observation i = a then weight i else 0) =
        ∑ i ∈ samples, ∑ a, if observation i = a then weight i else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ samples, weight i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp

/-- Expectations of observables under a weighted pushforward equal sample averages. -/
theorem weightedDistribution_expectation_eq
    {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (weight : ι → ℝ)
    (observable : α → ℝ) :
    ∑ a, weightedDistribution samples observation weight a * observable a =
      ∑ i ∈ samples, weight i * observable (observation i) := by
  classical
  unfold weightedDistribution
  calc
    (∑ a, (∑ i ∈ samples, if observation i = a then weight i else 0) *
        observable a) =
        ∑ a, ∑ i ∈ samples,
          (if observation i = a then weight i else 0) * observable a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
    _ = ∑ i ∈ samples, ∑ a,
        (if observation i = a then weight i else 0) * observable a := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ samples, weight i * observable (observation i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp

/-- Re-encoding a weighted pushforward by a finite equivalence is the
corresponding reindexing of its output mass. -/
theorem weightedDistribution_map_equiv
    {ι α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (samples : Finset ι) (observation : ι → α) (weight : ι → ℝ)
    (e : α ≃ β) :
    weightedDistribution samples (fun i => e (observation i)) weight =
      fun b => weightedDistribution samples observation weight (e.symm b) := by
  classical
  funext b
  unfold weightedDistribution
  apply Finset.sum_congr rfl
  intro i hi
  simp [Equiv.apply_eq_iff_eq_symm_apply]

/-- The first marginal of a weighted law of a pair is the weighted law of its
first observation. -/
theorem weightedDistribution_firstMarginal
    {ι α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (samples : Finset ι) (first : ι → α) (second : ι → β)
    (weight : ι → ℝ) :
    firstMarginal
        (weightedDistribution samples (fun i => (first i, second i)) weight) =
      weightedDistribution samples first weight := by
  funext a
  unfold firstMarginal weightedDistribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : first i = a <;> simp [h]

/-- The second marginal of a weighted law of a pair is the weighted law of its
second observation. -/
theorem weightedDistribution_secondMarginal
    {ι α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (samples : Finset ι) (first : ι → α) (second : ι → β)
    (weight : ι → ℝ) :
    secondMarginal
        (weightedDistribution samples (fun i => (first i, second i)) weight) =
      weightedDistribution samples second weight := by
  funext b
  unfold secondMarginal weightedDistribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : second i = b <;> simp [h]

/-- Contract the middle coordinate of a weighted law on triples. Summing over
that finite coordinate gives exactly the weighted law of the retained first
and last observations. -/
theorem weightedDistribution_contract_middle
    {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (samples : Finset ι) (first : ι → γ) (middle : ι → α)
    (last : ι → β) (weight : ι → ℝ) :
    (fun gb : γ × β =>
      ∑ a : α, weightedDistribution samples
        (fun i => (first i, (middle i, last i))) weight (gb.1, (a, gb.2))) =
      weightedDistribution samples (fun i => (first i, last i)) weight := by
  classical
  funext gb
  unfold weightedDistribution
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  cases gb with
  | mk g b =>
    by_cases hfirst : first i = g
    · by_cases hlast : last i = b
      · simp [hfirst, hlast, Prod.mk.injEq]
      · simp_all [Prod.mk.injEq]
    · simp_all [Prod.mk.injEq]

/-- Contract the last coordinate of a weighted law on triples. -/
theorem weightedDistribution_contract_last
    {ι α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (samples : Finset ι) (first : ι → γ) (middle : ι → α)
    (last : ι → β) (weight : ι → ℝ) :
    (fun ga : γ × α =>
      ∑ b : β, weightedDistribution samples
        (fun i => (first i, (middle i, last i))) weight (ga.1, (ga.2, b))) =
      weightedDistribution samples (fun i => (first i, middle i)) weight := by
  classical
  funext ga
  cases ga with
  | mk g a =>
    unfold weightedDistribution
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hfirst : first i = g
    · by_cases hmiddle : middle i = a
      · simp [hfirst, hmiddle, Prod.mk.injEq]
      · simp_all [Prod.mk.injEq]
    · simp_all [Prod.mk.injEq]

/-- Every statistic of the auxiliary `[1,N]` sign block and all-primes residue
is its logarithmically weighted sample average. -/
theorem liouvilleBlockResidue_expectation_eq
    (N H : ℕ)
    (observable : (Fin H → Bool) × Fin (liouvillePrimeModulus H) → ℝ) :
    (∑ state, liouvilleBlockResidueJointDistribution N H state *
        observable state) =
      ∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n *
          observable (liouvilleBooleanBlock H n, liouvillePrimeResidue H n) := by
  rw [liouvilleBlockResidueJointDistribution,
    weightedDistribution_expectation_eq]

/-- Every statistic under the reduced sign-block/medium-residue law equals its
exact logarithmic-window sample average. -/
theorem taoSingleBlockJoint_expectation_eq
    (x : ℝ) (omega : ℝ → ℝ) (epsilon : ℝ) (H : ℕ)
    (observable :
      (Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ) :
    (∑ state, taoSingleBlockJointDistribution x omega epsilon H state *
        observable state) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          observable (liouvilleBooleanBlock H n,
            taoMediumPrimeResidue epsilon H n) := by
  rw [taoSingleBlockJointDistribution, weightedDistribution_expectation_eq]

/-- The two-coordinate sign statistic is the corresponding weighted
Liouville correlation on Tao's actual logarithmic window. -/
theorem taoSingleBlock_two_coordinate_expectation
    (x : ℝ) (omega : ℝ → ℝ) (epsilon : ℝ) (H : ℕ) (i j : Fin H) :
    (∑ state, taoSingleBlockJointDistribution x omega epsilon H state *
        ((if state.1 i then (-1 : ℝ) else 1) *
         (if state.1 j then (-1 : ℝ) else 1))) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          (liouville (n + i.val + 1) : ℝ) *
          (liouville (n + j.val + 1) : ℝ) := by
  rw [taoSingleBlockJoint_expectation_eq]
  apply Finset.sum_congr rfl
  intro n hn
  have hi : (if liouvilleBooleanBlock H n i then (-1 : ℝ) else 1) =
      (liouville (n + i.val + 1) : ℝ) := by
    exact_mod_cast liouvilleBooleanBlock_sign H n i
  have hj : (if liouvilleBooleanBlock H n j then (-1 : ℝ) else 1) =
      (liouville (n + j.val + 1) : ℝ) := by
    exact_mod_cast liouvilleBooleanBlock_sign H n j
  rw [hi, hj]
  ring

/-- Exact expectation pushforward for the reduced two-array sign model on the
logarithmic window. -/
theorem taoLiouvillePairJoint_expectation_eq
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (observable :
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ) :
    (∑ state, taoLiouvillePairJointDistribution x omega a epsilon H state *
        observable state) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          observable (taoLiouvillePairBlock a H n,
            taoMediumPrimeResidue epsilon H n) := by
  rw [taoLiouvillePairJointDistribution, weightedDistribution_expectation_eq]

/-- Exact expectation pushforward for the shifted reduced two-array law. -/
theorem taoLiouvillePairShiftedJoint_expectation_eq
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ)
    (observable :
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ) :
    (∑ state, taoLiouvillePairShiftedJointDistribution
        x omega a epsilon H h state * observable state) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          observable (taoLiouvillePairBlock a H (n + h),
            taoMediumPrimeResidue epsilon H (n + h)) := by
  rw [taoLiouvillePairShiftedJointDistribution,
    weightedDistribution_expectation_eq]

/-- Each atom of the shifted joint law is the shifted indicator average with
the same logarithmic normalizer. -/
theorem taoLiouvillePairShiftedJointDistribution_atom_eq_average
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ)
    (target : (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target =
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega,
        (if (taoLiouvillePairBlock a H (n + h),
              taoMediumPrimeResidue epsilon H (n + h)) = target
          then (1 : ℝ) else 0) / (n : ℝ)) /
        taoLogWindowMass x omega := by
  change weightedDistribution
      (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
      (fun n => (taoLiouvillePairBlock a H (n + h),
        taoMediumPrimeResidue epsilon H (n + h)))
      (fun n => (1 / (n : ℝ)) / taoLogWindowMass x omega) target = _
  exact weightedDistribution_invWeight_eq_average
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (taoLiouvillePairBlock a H (n + h),
      taoMediumPrimeResidue epsilon H (n + h)))
    (taoLogWindowMass x omega) target

/-- Each atom of the unshifted reduced joint law is its normalized indicator
average on Tao's logarithmic window. -/
theorem taoLiouvillePairJointDistribution_atom_eq_average
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (target : (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    taoLiouvillePairJointDistribution x omega a epsilon H target =
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega,
        (if (taoLiouvillePairBlock a H n,
              taoMediumPrimeResidue epsilon H n) = target
          then (1 : ℝ) else 0) / (n : ℝ)) /
        taoLogWindowMass x omega := by
  change weightedDistribution
      (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
      (fun n => (taoLiouvillePairBlock a H n,
        taoMediumPrimeResidue epsilon H n))
      (fun n => (1 / (n : ℝ)) / taoLogWindowMass x omega) target = _
  exact weightedDistribution_invWeight_eq_average
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (fun n => (taoLiouvillePairBlock a H n,
      taoMediumPrimeResidue epsilon H n))
    (taoLogWindowMass x omega) target

/-- For every fixed finite state, the shifted and unshifted reduced-model
joint probabilities differ by a quantity tending to zero. This is the
finite-alphabet coordinate consequence of scalar shift invariance. -/
theorem tendsto_taoLiouvillePairShiftedJointDistribution_atom_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ)
    (target : (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    Tendsto (fun x =>
      |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
        taoLiouvillePairJointDistribution x omega a epsilon H target|)
      atTop (nhds 0) := by
  let observation : ℕ →
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) :=
    fun n => (taoLiouvillePairBlock a H n, taoMediumPrimeResidue epsilon H n)
  let indicator : ℕ → ℝ :=
    fun n => if observation n = target then 1 else 0
  have hindicator : ∀ n, |indicator n| ≤ 1 := by
    intro n
    by_cases hobs : observation n = target <;> simp [indicator, hobs]
  have hscalar :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.tendsto_logarithmicWindow_shift_weighted_average_difference
      omega homega_atTop homega_lower homega_upper h indicator hindicator
  have hrewrite : ∀ x,
      |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
        taoLiouvillePairJointDistribution x omega a epsilon H target| =
      |(∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, indicator (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) -
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, indicator n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ))| := by
    intro x
    rw [taoLiouvillePairShiftedJointDistribution_atom_eq_average,
      taoLiouvillePairJointDistribution_atom_eq_average]
    rfl
  exact (Filter.tendsto_congr' (Filter.Eventually.of_forall hrewrite)).2 hscalar

/-- The finite-state `ℓ¹` distance between the shifted and unshifted reduced
joint laws tends to zero for each fixed block size and fixed shift. -/
theorem tendsto_taoLiouvillePairShiftedJointDistribution_l1
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    Tendsto (fun x =>
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|)
      atTop (nhds 0) := by
  classical
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  have hpoint (target : stateType) : Tendsto (fun x =>
      |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
        taoLiouvillePairJointDistribution x omega a epsilon H target|)
      atTop (nhds 0) :=
    tendsto_taoLiouvillePairShiftedJointDistribution_atom_difference
      omega homega_atTop homega_lower homega_upper a epsilon H h target
  have hsum (s : Finset stateType) : Tendsto (fun x =>
      ∑ target ∈ s,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|)
      atTop (nhds 0) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert target s htarget ih =>
        simpa [Finset.sum_insert, htarget] using (hpoint target).add ih
  simpa [stateType] using hsum Finset.univ

/-- Sign selector used to realize the `ℓ¹` norm as a bounded scalar
observable. -/
private def realSign (y : ℝ) : ℝ := if y < 0 then -1 else 1

private theorem mul_realSign_eq_abs (y : ℝ) : y * realSign y = |y| := by
  by_cases hy : y < 0
  · simp [realSign, hy, abs_of_neg hy]
  · have hy' : 0 ≤ y := le_of_not_gt hy
    simp [realSign, hy, abs_of_nonneg hy']

private theorem abs_realSign_eq_one (y : ℝ) : |realSign y| = 1 := by
  by_cases hy : y < 0 <;> simp [realSign, hy]

/-- Quantitative total-variation estimate for the translated reduced joint
law. The scalar estimate is uniform over all bounded observables, so selecting
the sign of the atomwise difference gives the `ℓ¹` norm without a factor for
the alphabet size. -/
theorem eventually_taoLiouvillePairShiftedJointDistribution_l1_le_of_fits
    (omega : ℝ → ℝ)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H : ℕ) :
    ∀ᶠ x in atTop, ∀ h : ℕ,
      Nat.floor (x / omega x) < Nat.floor x →
      Nat.floor (x / omega x) + h ≤ Nat.floor x →
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target| ≤
        (3 * ((h : ℝ) /
          (Nat.floor (x / omega x) : ℝ))) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  let observation : ℕ → stateType := fun n =>
    (taoLiouvillePairBlock a H n, taoMediumPrimeResidue epsilon H n)
  have huniform :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_uniform_abs_logarithmicWindow_shift_weighted_average_sub_le_of_fits
      omega homega_lower homega_upper
  filter_upwards [huniform] with x huniform_x
  intro h hfloor_gap hshift
  let test : stateType → ℝ := fun target => realSign
    (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
      taoLiouvillePairJointDistribution x omega a epsilon H target)
  let f : ℕ → ℝ := fun n => test (observation n)
  have hf : ∀ n, |f n| ≤ 1 := by
    intro n
    simp [f, test, abs_realSign_eq_one]
  have hscalar := huniform_x h hfloor_gap hshift f hf
  have hshiftAverage :
      (∑ target, taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H h target * test target) =
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
    rw [taoLiouvillePairShiftedJoint_expectation_eq]
    unfold taoLogWindowWeight
    calc
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
          (1 / (n : ℝ) / taoLogWindowMass x omega) *
            test (taoLiouvillePairBlock a H (n + h),
              taoMediumPrimeResidue epsilon H (n + h))) =
        ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, (f (n + h) / (n : ℝ)) / taoLogWindowMass x omega := by
            apply Finset.sum_congr rfl
            intro n hn
            simp [f, test, observation]
            ring
      _ = (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, f (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
            rw [← Finset.sum_div]
            rfl
  have hunshiftedAverage :
      (∑ target, taoLiouvillePairJointDistribution
          x omega a epsilon H target * test target) =
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
    rw [taoLiouvillePairJoint_expectation_eq]
    unfold taoLogWindowWeight
    calc
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
          (1 / (n : ℝ) / taoLogWindowMass x omega) *
            test (taoLiouvillePairBlock a H n,
              taoMediumPrimeResidue epsilon H n)) =
        ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, (f n / (n : ℝ)) / taoLogWindowMass x omega := by
            apply Finset.sum_congr rfl
            intro n hn
            simp [f, test, observation]
            ring
      _ = (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, f n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
            rw [← Finset.sum_div]
            rfl
  have hnorm :
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) =
        ∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
            taoLiouvillePairJointDistribution x omega a epsilon H target) *
            test target := by
    apply Finset.sum_congr rfl
    intro target ht
    exact (mul_realSign_eq_abs _).symm
  have hdiff :
      (∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
            taoLiouvillePairJointDistribution x omega a epsilon H target) *
            test target) =
        (∑ target, taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H h target * test target) -
        (∑ target, taoLiouvillePairJointDistribution
          x omega a epsilon H target * test target) := by
    calc
      _ = ∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target *
            test target -
           taoLiouvillePairJointDistribution x omega a epsilon H target *
            test target) := by
        apply Finset.sum_congr rfl
        intro target ht
        ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [hshiftAverage, hunshiftedAverage] at hdiff
  have hsum_id :
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) =
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) -
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
    calc
      _ = (∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
            taoLiouvillePairJointDistribution x omega a epsilon H target) *
            test target) := hnorm
      _ = _ := hdiff
  rw [hsum_id]
  exact le_trans (le_abs_self _) hscalar

/-- **Uniform block-length translation bound.** The logarithmic-window
translation estimate is uniform over every finite block alphabet: the bound
does not depend on `H`, and one eventual threshold works simultaneously for
all block lengths and all shifts that fit in the window. This strengthens the
fixed-`H` formulation above and is the quantitative input needed when the
block length itself grows with `x`.
-/
theorem eventually_taoLiouvillePairShiftedJointDistribution_l1_le_uniform_block_of_fits
    (omega : ℝ → ℝ)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∀ᶠ x in atTop, ∀ H h : ℕ,
      Nat.floor (x / omega x) < Nat.floor x →
      Nat.floor (x / omega x) + h ≤ Nat.floor x →
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target| ≤
        (3 * ((h : ℝ) /
          (Nat.floor (x / omega x) : ℝ))) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
  have huniform :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_uniform_abs_logarithmicWindow_shift_weighted_average_sub_le_of_fits
      omega homega_lower homega_upper
  filter_upwards [huniform] with x huniform_x
  intro H h hfloor_gap hshift_fits
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  let observation : ℕ → stateType := fun n =>
    (taoLiouvillePairBlock a H n, taoMediumPrimeResidue epsilon H n)
  let test : stateType → ℝ := fun target => realSign
    (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
      taoLiouvillePairJointDistribution x omega a epsilon H target)
  let f : ℕ → ℝ := fun n => test (observation n)
  have hf : ∀ n, |f n| ≤ 1 := by
    intro n
    simp [f, test, abs_realSign_eq_one]
  have hscalar := huniform_x h hfloor_gap hshift_fits f hf
  have hshiftAverage :
      (∑ target, taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H h target * test target) =
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
    rw [taoLiouvillePairShiftedJoint_expectation_eq]
    unfold taoLogWindowWeight
    calc
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
          (1 / (n : ℝ) / taoLogWindowMass x omega) *
            test (taoLiouvillePairBlock a H (n + h),
              taoMediumPrimeResidue epsilon H (n + h))) =
        ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, (f (n + h) / (n : ℝ)) / taoLogWindowMass x omega := by
            apply Finset.sum_congr rfl
            intro n hn
            simp [f, test, observation]
            ring
      _ = (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, f (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
            rw [← Finset.sum_div]
            rfl
  have hunshiftedAverage :
      (∑ target, taoLiouvillePairJointDistribution
          x omega a epsilon H target * test target) =
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
    rw [taoLiouvillePairJoint_expectation_eq]
    unfold taoLogWindowWeight
    calc
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
          (1 / (n : ℝ) / taoLogWindowMass x omega) *
            test (taoLiouvillePairBlock a H n,
              taoMediumPrimeResidue epsilon H n)) =
        ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, (f n / (n : ℝ)) / taoLogWindowMass x omega := by
            apply Finset.sum_congr rfl
            intro n hn
            simp [f, test, observation]
            ring
      _ = (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, f n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
            rw [← Finset.sum_div]
            rfl
  have hnorm :
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) =
        ∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
            taoLiouvillePairJointDistribution x omega a epsilon H target) *
              test target := by
    apply Finset.sum_congr rfl
    intro target ht
    exact (mul_realSign_eq_abs _).symm
  have hdiff :
      (∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
            taoLiouvillePairJointDistribution x omega a epsilon H target) *
              test target) =
        (∑ target, taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H h target * test target) -
        (∑ target, taoLiouvillePairJointDistribution
          x omega a epsilon H target * test target) := by
    calc
      _ = ∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target *
            test target -
           taoLiouvillePairJointDistribution x omega a epsilon H target *
            test target) := by
        apply Finset.sum_congr rfl
        intro target ht
        ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  rw [hshiftAverage, hunshiftedAverage] at hdiff
  have hsum_id :
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) =
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f (n + h) / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) -
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, f n / (n : ℝ)) /
          (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
            x omega, 1 / (n : ℝ)) := by
    calc
      _ = (∑ target,
          (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
            taoLiouvillePairJointDistribution x omega a epsilon H target) *
              test target) := hnorm
      _ = _ := hdiff
  rw [hsum_id]
  exact le_trans (le_abs_self _) hscalar

/-- Growing block and shift total-variation convergence. The block length can
vary with `x`; only the shift fit and its rate relative to the window mass are
used. This is uniform in the finite alphabet size. -/
theorem tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_growing_block_and_shift
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ)
    (block shift : ℝ → ℕ)
    (hfit : ∀ᶠ x in atTop,
      Nat.floor (x / omega x) < Nat.floor x ∧
        Nat.floor (x / omega x) + shift x ≤ Nat.floor x)
    (hshift_rate : Tendsto (fun x =>
      (shift x : ℝ) /
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, 1 / (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun x =>
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution
            x omega a epsilon (block x) (shift x) target -
          taoLiouvillePairJointDistribution
            x omega a epsilon (block x) target|)
      atTop (nhds 0) := by
  let mass : ℝ → ℝ := fun x =>
    ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega, 1 / (n : ℝ)
  have hmass :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.tendsto_logWindowMass_atTop
      omega homega_atTop homega_lower homega_upper
  have hmass_pos : ∀ᶠ x in atTop, 0 < mass x :=
    hmass.eventually (Ioi_mem_atTop 0)
  have huniform :=
    eventually_taoLiouvillePairShiftedJointDistribution_l1_le_uniform_block_of_fits
      omega homega_lower homega_upper a epsilon
  have hbound : ∀ᶠ x in atTop,
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution
            x omega a epsilon (block x) (shift x) target -
          taoLiouvillePairJointDistribution
            x omega a epsilon (block x) target|) ≤
        3 * ((shift x : ℝ) / mass x) := by
    filter_upwards [huniform, hfit, hmass_pos, homega_lower, homega_upper]
      with x huniform_x hfitx hmassx hlo hup
    rcases hfitx with ⟨hfloor_gap, hshift_fits⟩
    have hratio : 1 ≤ x / omega x := by
      rw [le_div_iff₀ (by linarith : 0 < omega x)]
      nlinarith
    have hmpos : 0 < Nat.floor (x / omega x) :=
      Nat.floor_pos.mpr hratio
    have hmreal : 1 ≤ (Nat.floor (x / omega x) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hmpos)
    have hquot : (shift x : ℝ) /
        (Nat.floor (x / omega x) : ℝ) ≤ (shift x : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      have hshift_nonneg : 0 ≤ (shift x : ℝ) := Nat.cast_nonneg _
      nlinarith [hshift_nonneg, hmreal]
    have hnum :
        3 * ((shift x : ℝ) /
          (Nat.floor (x / omega x) : ℝ)) ≤ 3 * (shift x : ℝ) :=
      mul_le_mul_of_nonneg_left hquot (by norm_num)
    have hscaled := div_le_div_of_nonneg_right hnum hmassx.le
    have hraw := huniform_x (block x) (shift x) hfloor_gap hshift_fits
    exact le_trans hraw (by
      calc
        _ ≤ (3 * (shift x : ℝ)) / mass x := hscaled
        _ = 3 * ((shift x : ℝ) / mass x) := by ring)
  have hsmall : Tendsto (fun x => 3 * ((shift x : ℝ) / mass x))
      atTop (nhds 0) := by
    simpa [mass] using (tendsto_const_nhds.mul hshift_rate)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsmall
    (Filter.Eventually.of_forall fun x =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
    hbound

/-- The quantitative reduced-law total-variation estimate tends to zero for
each fixed shift. Its bound is independent of the finite alphabet's
cardinality. -/
theorem tendsto_taoLiouvillePairShiftedJointDistribution_l1_from_uniform_bound
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    Tendsto (fun x =>
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|)
      atTop (nhds 0) := by
  let mass : ℝ → ℝ := fun x =>
    ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega, 1 / (n : ℝ)
  have hmass :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.tendsto_logWindowMass_atTop
      omega homega_atTop homega_lower homega_upper
  have hsmall : Tendsto (fun x => (3 * (h : ℝ)) / mass x)
      atTop (nhds 0) := by
    have hinv : Tendsto (fun x => (mass x)⁻¹) atTop (nhds 0) :=
      hmass.inv_tendsto_atTop
    simpa [mass, div_eq_mul_inv] using
      (tendsto_const_nhds.mul hinv :
        Tendsto (fun x => (3 * (h : ℝ)) * (mass x)⁻¹)
          atTop (nhds (3 * (h : ℝ) * 0)))
  have hshift : ∀ᶠ (x : ℝ) in atTop,
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) ≤
        (3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ))) / mass x := by
    have hall := eventually_taoLiouvillePairShiftedJointDistribution_l1_le_of_fits
      omega homega_lower homega_upper a epsilon H
    have hfit :=
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_floor_gap_ge_fixed
        omega homega_atTop homega_upper h
    by_cases hh : h = 0
    · subst h
      filter_upwards with x
      have heq : taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H 0 =
          taoLiouvillePairJointDistribution x omega a epsilon H := by
        funext target
        simp [taoLiouvillePairShiftedJointDistribution,
          taoLiouvillePairJointDistribution]
      rw [heq]
      simp
    · have hhpos : 0 < h := Nat.pos_of_ne_zero hh
      filter_upwards [hall, hfit] with x hallx hfitx
      have hfloor_gap : Nat.floor (x / omega x) < Nat.floor x := by omega
      simpa [mass] using hallx h hfloor_gap hfitx
  have hmass_pos : ∀ᶠ x in atTop, 0 < mass x :=
    hmass.eventually (Ioi_mem_atTop 0)
  have hupper : ∀ᶠ (x : ℝ) in atTop,
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H h target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) ≤
        (3 * (h : ℝ)) / mass x := by
    filter_upwards [hshift, hmass_pos, homega_lower, homega_upper]
      with x hbound hmassx hlo hup
    have hratio : 1 ≤ x / omega x := by
      rw [le_div_iff₀ (by linarith : 0 < omega x)]
      nlinarith
    have hmpos : 0 < Nat.floor (x / omega x) :=
      Nat.floor_pos.mpr hratio
    have hmreal : 1 ≤ (Nat.floor (x / omega x) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hmpos)
    have hquot : (h : ℝ) / (Nat.floor (x / omega x) : ℝ) ≤ (h : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      have hh_nonneg : 0 ≤ (h : ℝ) := Nat.cast_nonneg _
      nlinarith [hh_nonneg, hmreal]
    have hnum :
        3 * ((h : ℝ) / (Nat.floor (x / omega x) : ℝ)) ≤ 3 * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hquot (by norm_num)
    have hscaled := div_le_div_of_nonneg_right hnum hmassx.le
    exact le_trans hbound hscaled
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsmall
    (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    hupper

/-- A growing shift still gives total-variation convergence for a fixed block
whenever it fits in the window and is `o` of the logarithmic-window mass.
The block size is fixed here; Tao's scale-dependent block still needs a
separate uniform entropy estimate. -/
theorem tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_growing_shift
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H : ℕ) (shift : ℝ → ℕ)
    (hfit : ∀ᶠ x in atTop,
      Nat.floor (x / omega x) < Nat.floor x ∧
        Nat.floor (x / omega x) + shift x ≤ Nat.floor x)
    (hshift_rate : Tendsto (fun x =>
      (shift x : ℝ) /
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, 1 / (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun x =>
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H (shift x) target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|)
      atTop (nhds 0) := by
  let mass : ℝ → ℝ := fun x =>
    ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega, 1 / (n : ℝ)
  have hall := eventually_taoLiouvillePairShiftedJointDistribution_l1_le_of_fits
    omega homega_lower homega_upper a epsilon H
  have hmass :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.tendsto_logWindowMass_atTop
      omega homega_atTop homega_lower homega_upper
  have hmass_pos : ∀ᶠ x in atTop, 0 < mass x :=
    hmass.eventually (Ioi_mem_atTop 0)
  have hbound : ∀ᶠ (x : ℝ) in atTop,
      (∑ target,
        |taoLiouvillePairShiftedJointDistribution x omega a epsilon H (shift x) target -
          taoLiouvillePairJointDistribution x omega a epsilon H target|) ≤
        (3 : ℝ) * ((shift x : ℝ) / mass x) := by
    filter_upwards [hall, hfit, hmass_pos, homega_lower, homega_upper]
      with x hallx hfitx hmassx hlo hup
    rcases hfitx with ⟨hfloor_gap, hshift_fits⟩
    have hratio : 1 ≤ x / omega x := by
      rw [le_div_iff₀ (by linarith : 0 < omega x)]
      nlinarith
    have hmpos : 0 < Nat.floor (x / omega x) :=
      Nat.floor_pos.mpr hratio
    have hmreal : 1 ≤ (Nat.floor (x / omega x) : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hmpos)
    have hquot : (shift x : ℝ) /
        (Nat.floor (x / omega x) : ℝ) ≤ (shift x : ℝ) := by
      apply (div_le_iff₀ (by positivity)).2
      have hshift_nonneg : 0 ≤ (shift x : ℝ) := Nat.cast_nonneg _
      nlinarith [hshift_nonneg, hmreal]
    have hnum :
        3 * ((shift x : ℝ) / (Nat.floor (x / omega x) : ℝ)) ≤
          3 * (shift x : ℝ) :=
      mul_le_mul_of_nonneg_left hquot (by norm_num)
    have hscaled := div_le_div_of_nonneg_right hnum hmassx.le
    have hraw := hallx (shift x) hfloor_gap hshift_fits
    exact le_trans hraw (by
      calc
        _ ≤ (3 * (shift x : ℝ)) / mass x := hscaled
        _ = 3 * ((shift x : ℝ) / mass x) := by ring)
  have hsmall : Tendsto (fun x => (3 : ℝ) * ((shift x : ℝ) / mass x))
      atTop (nhds 0) := by
    simpa [mass] using (tendsto_const_nhds.mul hshift_rate)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsmall
    (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    hbound

/-- The first/second array statistic recovers a two-point λ-correlation at
arbitrary positions within Tao's block. -/
theorem taoLiouvillePair_correlation_expectation
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (i j : Fin H) :
    (∑ state, taoLiouvillePairJointDistribution x omega a epsilon H state *
        ((if (state.1 i).1 then (-1 : ℝ) else 1) *
         (if (state.1 j).2 then (-1 : ℝ) else 1))) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          (liouville (a.val * n + i.val + 1) : ℝ) *
          (liouville (a.val * n + j.val + 1) : ℝ) := by
  rw [taoLiouvillePairJoint_expectation_eq]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hi, _⟩ := taoLiouvillePairBlock_sign a H n i
  obtain ⟨_, hj⟩ := taoLiouvillePairBlock_sign a H n j
  have hiReal :
      (if (taoLiouvillePairBlock a H n i).1 then (-1 : ℝ) else 1) =
        (liouville (a.val * n + i.val + 1) : ℝ) := by exact_mod_cast hi
  have hjReal :
      (if (taoLiouvillePairBlock a H n j).2 then (-1 : ℝ) else 1) =
        (liouville (a.val * n + j.val + 1) : ℝ) := by exact_mod_cast hj
  rw [hiReal, hjReal]
  ring

/-- Projecting the logarithmic joint law from cutoff `K` to cutoff `H`
recovers the law constructed directly at `H`. -/
theorem liouvilleBlockResidueJoint_pushforward
    (N H K : ℕ) (hHK : H ≤ K)
    (state : (Fin H → Bool) × Fin (liouvillePrimeModulus H)) :
    weightedDistribution Finset.univ (liouvilleStageRestrict hHK)
      (liouvilleBlockResidueJointDistribution N K) state =
      liouvilleBlockResidueJointDistribution N H state := by
  let delta :
      ((Fin H → Bool) × Fin (liouvillePrimeModulus H)) → ℝ :=
    fun s => if s = state then 1 else 0
  have hpush := weightedDistribution_expectation_eq
    (Finset.univ : Finset ((Fin K → Bool) × Fin (liouvillePrimeModulus K)))
    (liouvilleStageRestrict hHK)
    (liouvilleBlockResidueJointDistribution N K) delta
  have hcollapse :
      (∑ s, weightedDistribution Finset.univ (liouvilleStageRestrict hHK)
          (liouvilleBlockResidueJointDistribution N K) s * delta s) =
        weightedDistribution Finset.univ (liouvilleStageRestrict hHK)
          (liouvilleBlockResidueJointDistribution N K) state := by
    simp [delta]
  rw [hcollapse] at hpush
  have hK := liouvilleBlockResidue_expectation_eq N K
    (fun s => delta (liouvilleStageRestrict hHK s))
  have hH := liouvilleBlockResidue_expectation_eq N H delta
  have hsample :
      (∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n *
          delta (liouvilleStageRestrict hHK
            (liouvilleBooleanBlock K n, liouvillePrimeResidue K n))) =
      ∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n *
          delta (liouvilleBooleanBlock H n, liouvillePrimeResidue H n) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [liouvilleStageRestrict_observation_eq H K n hHK]
  calc
    weightedDistribution Finset.univ (liouvilleStageRestrict hHK)
        (liouvilleBlockResidueJointDistribution N K) state =
      ∑ s, liouvilleBlockResidueJointDistribution N K s *
        delta (liouvilleStageRestrict hHK s) := hpush
    _ = ∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n *
          delta (liouvilleStageRestrict hHK
            (liouvilleBooleanBlock K n, liouvillePrimeResidue K n)) := hK
    _ = ∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n *
          delta (liouvilleBooleanBlock H n, liouvillePrimeResidue H n) := hsample
    _ = ∑ s, liouvilleBlockResidueJointDistribution N H s * delta s := hH.symm
    _ = liouvilleBlockResidueJointDistribution N H state := by simp [delta]

/-- Expectations of statistics of Tao's Boolean Liouville block are exact
logarithmic sample averages. -/
theorem liouvilleBlock_expectation_eq
    (N H : ℕ) (observable : (Fin H → Bool) → ℝ) :
    (∑ block, liouvilleBlockDistribution N H block * observable block) =
      ∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n * observable (liouvilleBooleanBlock H n) := by
  rw [liouvilleBlockDistribution, weightedDistribution_expectation_eq]

/-- A two-coordinate sign statistic of the finite block is the corresponding
logarithmically weighted Liouville correlation. -/
theorem liouvilleBlock_two_coordinate_expectation
    (N H : ℕ) (i j : Fin H) :
    (∑ block, liouvilleBlockDistribution N H block *
        ((if block i then (-1 : ℝ) else 1) *
         (if block j then (-1 : ℝ) else 1))) =
      ∑ n ∈ Finset.Icc 1 N,
        liouvilleLogWeight N n *
          (liouville (n + i.val + 1) : ℝ) *
          (liouville (n + j.val + 1) : ℝ) := by
  rw [liouvilleBlock_expectation_eq]
  apply Finset.sum_congr rfl
  intro n hn
  have hi : (if liouvilleBooleanBlock H n i then (-1 : ℝ) else 1) =
      (liouville (n + i.val + 1) : ℝ) := by
    exact_mod_cast liouvilleBooleanBlock_sign H n i
  have hj : (if liouvilleBooleanBlock H n j then (-1 : ℝ) else 1) =
      (liouville (n + j.val + 1) : ℝ) := by
    exact_mod_cast liouvilleBooleanBlock_sign H n j
  rw [hi, hj]
  ring

/-- The logarithmic mass is positive on every nonempty positive interval. -/
theorem liouvilleLogWindowMass_pos (N : ℕ) (hN : 0 < N) :
    0 < liouvilleLogWindowMass N := by
  have hN1 : 1 ≤ N := hN
  have hone_mem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hsum : (1 : ℝ) ≤ liouvilleLogWindowMass N := by
    unfold liouvilleLogWindowMass
    calc
      (1 : ℝ) = 1 / (1 : ℝ) := by norm_num
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) := by
        have hsingle := Finset.single_le_sum
          (f := fun n : ℕ => 1 / (n : ℝ)) (fun n hn => by
          have hnpos : 0 < (n : ℝ) := by
            exact_mod_cast (Finset.mem_Icc.mp hn).1
          positivity) hone_mem
        simpa using hsingle
  linarith

/-- The normalized logarithmic weights on `[1,N]` sum to one. -/
theorem liouvilleLogWeight_sum_eq_one (N : ℕ) (hN : 0 < N) :
    ∑ n ∈ Finset.Icc 1 N, liouvilleLogWeight N n = 1 := by
  have hmass_pos := liouvilleLogWindowMass_pos N hN
  unfold liouvilleLogWeight
  rw [← Finset.sum_div]
  rw [← liouvilleLogWindowMass]
  exact div_self (ne_of_gt hmass_pos)

/-- The reduced sign-block/medium-residue law has total mass one on every
nonempty window. -/
theorem taoSingleBlockJointDistribution_sum_eq_one
    (x : ℝ) (omega : ℝ → ℝ) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    ∑ state, taoSingleBlockJointDistribution x omega epsilon H state = 1 := by
  rw [taoSingleBlockJointDistribution, weightedDistribution_sum_eq_sum_weights]
  exact taoLogWindowWeight_sum_eq_one x omega hwindow

/-- Every atom of the reduced sign-block/medium-residue law has nonnegative
mass. -/
theorem taoSingleBlockJointDistribution_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (state : (Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    0 ≤ taoSingleBlockJointDistribution x omega epsilon H state := by
  apply weightedDistribution_nonneg
  intro n hn
  unfold taoLogWindowWeight
  have hnpos := (Finset.mem_filter.mp hn).2.1
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  exact div_nonneg (by positivity)
    (taoLogWindowMass_pos x omega hwindow).le

/-- Normalization of the reduced two-array λ-sign law. -/
theorem taoLiouvillePairJointDistribution_sum_eq_one
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    ∑ state, taoLiouvillePairJointDistribution x omega a epsilon H state = 1 := by
  rw [taoLiouvillePairJointDistribution, weightedDistribution_sum_eq_sum_weights]
  exact taoLogWindowWeight_sum_eq_one x omega hwindow

/-- Nonnegative atoms of the reduced two-array λ-sign law. -/
theorem taoLiouvillePairJointDistribution_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (state : (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    0 ≤ taoLiouvillePairJointDistribution x omega a epsilon H state := by
  apply weightedDistribution_nonneg
  intro n hn
  unfold taoLogWindowWeight
  have hnpos := (Finset.mem_filter.mp hn).2.1
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  exact div_nonneg (by positivity)
    (taoLogWindowMass_pos x omega hwindow).le

/-- The sign-block marginal law is normalized and nonnegative. -/
theorem taoLiouvillePairBlockDistribution_sum_eq_one
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    ∑ block, taoLiouvillePairBlockDistribution x omega a epsilon H block = 1 := by
  unfold taoLiouvillePairBlockDistribution firstMarginal
  rw [← Fintype.sum_prod_type]
  exact taoLiouvillePairJointDistribution_sum_eq_one x omega a epsilon H hwindow

theorem taoLiouvillePairBlockDistribution_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (block : Fin H → Bool × Bool) :
    0 ≤ taoLiouvillePairBlockDistribution x omega a epsilon H block := by
  unfold taoLiouvillePairBlockDistribution firstMarginal
  exact Finset.sum_nonneg fun residue _ =>
    taoLiouvillePairJointDistribution_nonneg x omega a epsilon H hwindow
      (block, residue)

/-- Normalization of the translated finite law, using the original window
weights and the translated observation. -/
theorem taoLiouvillePairShiftedJointDistribution_sum_eq_one
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    ∑ state, taoLiouvillePairShiftedJointDistribution
      x omega a epsilon H h state = 1 := by
  rw [taoLiouvillePairShiftedJointDistribution,
    weightedDistribution_sum_eq_sum_weights]
  exact taoLogWindowWeight_sum_eq_one x omega hwindow

/-- Nonnegative atoms of the translated finite law. -/
theorem taoLiouvillePairShiftedJointDistribution_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (state : (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    0 ≤ taoLiouvillePairShiftedJointDistribution
      x omega a epsilon H h state := by
  apply weightedDistribution_nonneg
  intro n hn
  unfold taoLogWindowWeight
  have hnpos := (Finset.mem_filter.mp hn).2.1
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  exact div_nonneg (by positivity)
    (taoLogWindowMass_pos x omega hwindow).le

/-- Every atom of a normalized finite nonnegative mass function lies in the
unit interval. -/
theorem probabilityMass_mem_Icc_of_sum_eq_one
    {α : Type*} [Fintype α] (mass : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ mass a)
    (hsum : ∑ a, mass a = 1) (a : α) :
    mass a ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact hnonneg a
  · have hle : mass a ≤ ∑ b, mass b :=
      Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
    simpa [hsum] using hle

/-- Shannon entropy of a normalized nonnegative finite mass function is
nonnegative, including when some atoms have mass zero. -/
theorem shannonEntropy_nonneg_of_probability
    {α : Type*} [Fintype α] (mass : α → ℝ)
    (hnonneg : ∀ a, 0 ≤ mass a) (hsum : ∑ a, mass a = 1) :
    0 ≤ shannonEntropy mass := by
  rw [shannonEntropy_eq_sum_negMulLog]
  apply Finset.sum_nonneg
  intro a _
  have ha := probabilityMass_mem_Icc_of_sum_eq_one mass hnonneg hsum a
  exact Real.negMulLog_nonneg ha.1 ha.2

/-- Marginals of a normalized finite nonnegative joint law are probability
vectors. -/
theorem firstMarginal_mem_Icc_of_joint_probability
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hnonneg : ∀ z, 0 ≤ p z)
    (hsum : ∑ z, p z = 1) (a : α) :
    firstMarginal p a ∈ Set.Icc (0 : ℝ) 1 := by
  have hsumFirst : ∑ a, firstMarginal p a = 1 := by
    calc
      ∑ a, firstMarginal p a = ∑ z, p z := by
        unfold firstMarginal
        rw [← Fintype.sum_prod_type]
      _ = 1 := hsum
  exact probabilityMass_mem_Icc_of_sum_eq_one (firstMarginal p)
    (fun a => Finset.sum_nonneg fun b _ => hnonneg (a, b))
    hsumFirst a

/-- The second marginal of a normalized finite nonnegative joint law is also
a probability vector. -/
theorem secondMarginal_mem_Icc_of_joint_probability
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hnonneg : ∀ z, 0 ≤ p z)
    (hsum : ∑ z, p z = 1) (b : β) :
    secondMarginal p b ∈ Set.Icc (0 : ℝ) 1 := by
  have hsumSecond : ∑ b, secondMarginal p b = 1 := by
    calc
      ∑ b, secondMarginal p b = ∑ z, p z := by
        unfold secondMarginal
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      _ = 1 := hsum
  exact probabilityMass_mem_Icc_of_sum_eq_one (secondMarginal p)
    (fun b => Finset.sum_nonneg fun a _ => hnonneg (a, b))
    hsumSecond b

set_option maxHeartbeats 500000
/-- For each fixed finite block and shift, the entropy of the translated
reduced joint law converges to the entropy of the unshifted law. This follows
from fixed-alphabet `ℓ¹` convergence and uniform continuity of the scalar
entropy summand; it is not uniform as the block size grows. -/
theorem tendsto_taoLiouvillePairShiftedJointEntropy_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    Tendsto (fun x =>
      |shannonEntropy (taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H h) -
        shannonEntropy (taoLiouvillePairJointDistribution
          x omega a epsilon H)|) atTop (nhds 0) := by
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have hshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      taoLiouvillePairShiftedJointDistribution
        x omega a epsilon H h state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one
      (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H h hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H h hx) state
  have hunshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      taoLiouvillePairJointDistribution
        x omega a epsilon H state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one
      (taoLiouvillePairJointDistribution x omega a epsilon H)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) state
  exact tendsto_shannonEntropy_difference_of_l1
    (fun x => taoLiouvillePairShiftedJointDistribution x omega a epsilon H h)
    (fun x => taoLiouvillePairJointDistribution x omega a epsilon H)
    hshiftedProbability hunshiftedProbability
    (tendsto_taoLiouvillePairShiftedJointDistribution_l1_from_uniform_bound
      omega homega_atTop homega_lower homega_upper a epsilon H h)

/-- The translated finite block entropy converges to the unshifted block
entropy for each fixed block length and fixed shift. This uses contraction of
`ℓ¹` distance under marginalization and fixed-alphabet entropy continuity; no
modulus uniform in the block length is asserted. -/
theorem tendsto_taoLiouvillePairShiftedBlockEntropy_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    Tendsto (fun x =>
      |shannonEntropy (taoLiouvillePairShiftedBlockDistribution
          x omega a H h) -
        shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H)|) atTop (nhds 0) := by
  let blockType := Fin H → Bool × Bool
  let residueType := Fin (taoMediumPrimeModulus epsilon H)
  let shifted : ℝ → blockType × residueType → ℝ := fun x =>
    taoLiouvillePairShiftedJointDistribution x omega a epsilon H h
  let unshifted : ℝ → blockType × residueType → ℝ := fun x =>
    taoLiouvillePairJointDistribution x omega a epsilon H
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have hshiftedProbability : ∀ᶠ x in atTop, ∀ block : blockType,
      taoLiouvillePairShiftedBlockDistribution x omega a H h block ∈
        Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro block
    rw [taoLiouvillePairShiftedBlockDistribution_eq_firstMarginal]
    exact firstMarginal_mem_Icc_of_joint_probability (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H h hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H h hx) block
  have hunshiftedProbability : ∀ᶠ x in atTop, ∀ block : blockType,
      taoLiouvillePairBlockDistribution x omega a epsilon H block ∈
        Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro block
    change firstMarginal (unshifted x) block ∈ Set.Icc (0 : ℝ) 1
    exact firstMarginal_mem_Icc_of_joint_probability (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) block
  have hmarginal := tendsto_firstMarginal_l1_of_tendsto_joint_l1
    shifted unshifted
    (tendsto_taoLiouvillePairShiftedJointDistribution_l1
      omega homega_atTop homega_lower homega_upper a epsilon H h)
  have hrewrite : ∀ x,
      (∑ block, |taoLiouvillePairShiftedBlockDistribution
          x omega a H h block - taoLiouvillePairBlockDistribution
          x omega a epsilon H block|) =
        ∑ block, |firstMarginal (shifted x) block -
          firstMarginal (unshifted x) block| := by
    intro x
    apply Finset.sum_congr rfl
    intro block _
    rw [taoLiouvillePairShiftedBlockDistribution_eq_firstMarginal]
    rfl
  have hmarginal' :=
    (Filter.tendsto_congr' (Filter.Eventually.of_forall hrewrite)).2 hmarginal
  exact tendsto_shannonEntropy_difference_of_l1
    (fun x => taoLiouvillePairShiftedBlockDistribution x omega a H h)
    (fun x => taoLiouvillePairBlockDistribution x omega a epsilon H)
    hshiftedProbability hunshiftedProbability hmarginal'

set_option maxHeartbeats 200000

/-- Entropy of the fixed finite reduced law is stable under a fitting growing
shift whenever the shift is `o` of the logarithmic-window mass. -/
theorem tendsto_taoLiouvillePairShiftedJointEntropy_difference_of_growing_shift
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H : ℕ) (shift : ℝ → ℕ)
    (hfit : ∀ᶠ x in atTop,
      Nat.floor (x / omega x) < Nat.floor x ∧
        Nat.floor (x / omega x) + shift x ≤ Nat.floor x)
    (hshift_rate : Tendsto (fun x =>
      (shift x : ℝ) /
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, 1 / (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun x =>
      |shannonEntropy (taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H (shift x)) -
        shannonEntropy (taoLiouvillePairJointDistribution
          x omega a epsilon H)|) atTop (nhds 0) := by
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  let shifted : ℝ → stateType → ℝ := fun x =>
    taoLiouvillePairShiftedJointDistribution x omega a epsilon H (shift x)
  let unshifted : ℝ → stateType → ℝ := fun x =>
    taoLiouvillePairJointDistribution x omega a epsilon H
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have hshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      shifted x state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H (shift x) hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H (shift x) hx) state
  have hunshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      unshifted x state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) state
  exact tendsto_shannonEntropy_difference_of_l1
    shifted unshifted hshiftedProbability hunshiftedProbability
    (tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_growing_shift
      omega homega_atTop homega_lower homega_upper a epsilon H shift hfit hshift_rate)

/-- Mutual information between the block and the medium-prime residue is
asymptotically unchanged by each fixed shift in the reduced model. The bound
is pointwise in the block size and shift, not uniform in either parameter. -/
theorem tendsto_taoLiouvillePairShiftedJointMutualInformation_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    Tendsto (fun x =>
      |mutualInformation (taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H h) -
        mutualInformation (taoLiouvillePairJointDistribution
          x omega a epsilon H)|) atTop (nhds 0) := by
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  let shifted : ℝ → stateType → ℝ :=
    fun x => taoLiouvillePairShiftedJointDistribution x omega a epsilon H h
  let unshifted : ℝ → stateType → ℝ :=
    fun x => taoLiouvillePairJointDistribution x omega a epsilon H
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have hshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      shifted x state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H h hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H h hx) state
  have hunshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      unshifted x state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) state
  have hshiftedFirst : ∀ᶠ x in atTop, ∀ block : Fin H → Bool × Bool,
      firstMarginal (shifted x) block ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro block
    exact firstMarginal_mem_Icc_of_joint_probability (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H h hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H h hx) block
  have hunshiftedFirst : ∀ᶠ x in atTop, ∀ block : Fin H → Bool × Bool,
      firstMarginal (unshifted x) block ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro block
    exact firstMarginal_mem_Icc_of_joint_probability (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) block
  have hshiftedSecond : ∀ᶠ x in atTop, ∀ residue : Fin (taoMediumPrimeModulus epsilon H),
      secondMarginal (shifted x) residue ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro residue
    exact secondMarginal_mem_Icc_of_joint_probability (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H h hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H h hx) residue
  have hunshiftedSecond : ∀ᶠ x in atTop, ∀ residue : Fin (taoMediumPrimeModulus epsilon H),
      secondMarginal (unshifted x) residue ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro residue
    exact secondMarginal_mem_Icc_of_joint_probability (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) residue
  exact tendsto_mutualInformation_difference_of_l1
    shifted unshifted hshiftedProbability hunshiftedProbability
    hshiftedFirst hunshiftedFirst hshiftedSecond hunshiftedSecond
    (tendsto_taoLiouvillePairShiftedJointDistribution_l1_from_uniform_bound
      omega homega_atTop homega_lower homega_upper a epsilon H h)

/-- The empirical law of any observation has total mass one on a nonempty sample set. -/
theorem empiricalDistribution_sum_eq_one
    {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (hsamples : samples.Nonempty) :
    ∑ a, empiricalDistribution samples observation a = 1 := by
  have hcard : samples.card =
      ∑ a, (samples.filter fun i => observation i = a).card := by
    simpa using
      (Finset.card_eq_sum_card_fiberwise (f := observation) (s := samples)
        (t := Finset.univ) (H := fun _ _ => Finset.mem_univ _))
  have hcard_cast :
      ∑ a, ((samples.filter fun i => observation i = a).card : ℝ) =
        (samples.card : ℝ) := by
    rw [← Nat.cast_sum, hcard]
  have hdenom : (samples.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr hsamples)
  unfold empiricalDistribution
  calc
    (∑ a, ((samples.filter fun i => observation i = a).card : ℝ) /
        (samples.card : ℝ)) =
        (∑ a, ((samples.filter fun i => observation i = a).card : ℝ)) /
          (samples.card : ℝ) := by rw [Finset.sum_div]
    _ = 1 := by rw [hcard_cast, div_self hdenom]

/-- Empirical probabilities are nonnegative. -/
theorem empiricalDistribution_nonneg
    {ι α : Type*} [Fintype α] [DecidableEq α]
    (samples : Finset ι) (observation : ι → α) (hsamples : samples.Nonempty)
    (a : α) : 0 ≤ empiricalDistribution samples observation a := by
  have hcard : 0 < samples.card := Finset.card_pos.mpr hsamples
  unfold empiricalDistribution
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The positive-`N` empirical law of finite Liouville blocks is normalized. -/
theorem liouvilleBlockDistribution_sum_eq_one
    (N H : ℕ) (hN : 0 < N) :
    ∑ block, liouvilleBlockDistribution N H block = 1 := by
  rw [liouvilleBlockDistribution, weightedDistribution_sum_eq_sum_weights]
  exact liouvilleLogWeight_sum_eq_one N hN

/-- The finite Liouville block law has nonnegative masses. -/
theorem liouvilleBlockDistribution_nonneg
    (N H : ℕ) (hN : 0 < N) (block : Fin H → Bool) :
    0 ≤ liouvilleBlockDistribution N H block := by
  have hN1 : 1 ≤ N := by omega
  apply weightedDistribution_nonneg
  intro n hn
  unfold liouvilleLogWeight
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact div_nonneg (by positivity) (liouvilleLogWindowMass_pos N hN).le

/-- The auxiliary `[1,N]` sign-block/all-primes-residue law is normalized. -/
theorem liouvilleBlockResidueJoint_sum_eq_one
    (N H : ℕ) (hN : 0 < N) :
    ∑ state, liouvilleBlockResidueJointDistribution N H state = 1 := by
  rw [liouvilleBlockResidueJointDistribution, weightedDistribution_sum_eq_sum_weights]
  exact liouvilleLogWeight_sum_eq_one N hN

/-- The auxiliary `[1,N]` sign-block/all-primes-residue law has nonnegative masses. -/
theorem liouvilleBlockResidueJoint_nonneg
    (N H : ℕ) (hN : 0 < N)
    (state : (Fin H → Bool) × Fin (liouvillePrimeModulus H)) :
    0 ≤ liouvilleBlockResidueJointDistribution N H state := by
  apply weightedDistribution_nonneg
  intro n hn
  unfold liouvilleLogWeight
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact div_nonneg (by positivity) (liouvilleLogWindowMass_pos N hN).le

/--
Shannon entropy is additive for the product of two finite probability mass
functions. The hypotheses state nonnegativity and total mass one explicitly.
-/
theorem shannonEntropy_independentProduct
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α → ℝ) (q : β → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a) (hq_nonneg : ∀ b, 0 ≤ q b)
    (hp_sum : ∑ a, p a = 1) (hq_sum : ∑ b, q b = 1) :
    shannonEntropy (independentProductMass p q) =
      shannonEntropy p + shannonEntropy q := by
  have hpoint (a : α) (b : β) :
      p a * q b * Real.log (p a * q b) =
        p a * q b * Real.log (p a) + p a * q b * Real.log (q b) := by
    by_cases hpa : p a = 0
    · simp [hpa]
    by_cases hqb : q b = 0
    · simp [hqb]
    have hpa_pos : 0 < p a := lt_of_le_of_ne (hp_nonneg a) (Ne.symm hpa)
    have hqb_pos : 0 < q b := lt_of_le_of_ne (hq_nonneg b) (Ne.symm hqb)
    rw [Real.log_mul (ne_of_gt hpa_pos) (ne_of_gt hqb_pos)]
    ring
  unfold shannonEntropy independentProductMass
  rw [Fintype.sum_prod_type]
  simp_rw [hpoint]
  simp_rw [Finset.sum_add_distrib]
  have hleft :
      (∑ a, ∑ b, p a * q b * Real.log (p a)) =
        ∑ a, p a * Real.log (p a) := by
    calc
      (∑ a, ∑ b, p a * q b * Real.log (p a)) =
          ∑ a, (p a * Real.log (p a)) * (∑ b, q b) := by
        apply Finset.sum_congr rfl
        intro a _
        calc
          (∑ b, p a * q b * Real.log (p a)) =
              ∑ b, (p a * Real.log (p a)) * q b := by
            apply Finset.sum_congr rfl
            intro b _
            ring
          _ = (p a * Real.log (p a)) * (∑ b, q b) := by
            rw [← Finset.mul_sum]
      _ = ∑ a, p a * Real.log (p a) := by simp [hq_sum]
  have hright :
      (∑ a, ∑ b, p a * q b * Real.log (q b)) =
        ∑ b, q b * Real.log (q b) := by
    calc
      (∑ a, ∑ b, p a * q b * Real.log (q b)) =
          ∑ b, (∑ a, p a) * (q b * Real.log (q b)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        calc
          (∑ a, p a * q b * Real.log (q b)) =
              ∑ a, p a * (q b * Real.log (q b)) := by
            apply Finset.sum_congr rfl
            intro a _
            ring
          _ = (∑ a, p a) * (q b * Real.log (q b)) := by
            rw [← Finset.sum_mul]
      _ = ∑ b, q b * Real.log (q b) := by simp [hp_sum]
  rw [hleft, hright]
  ring

private theorem scalar_kl_summand_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) := by
  by_cases ha0 : a = 0
  · simp [ha0, hb.le]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hlog : Real.log (b / a) ≤ b / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
  have hmul := mul_le_mul_of_nonneg_left hlog ha_pos.le
  have hinv : Real.log (a / b) = -Real.log (b / a) := by
    rw [Real.log_div ha_pos.ne' hb.ne', Real.log_div hb.ne' ha_pos.ne']
    ring
  have harith : a * (b / a - 1) = b - a := by
    field_simp [ha_pos.ne']
  rw [hinv]
  linarith

private theorem scalar_kl_summand_nonneg_of_support
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsupport : a = 0 ∨ 0 < b) :
    0 ≤ a * Real.log (a / b) - (a - b) := by
  rcases hsupport with ha0 | hbpos
  · simp [ha0]
    exact hb
  · exact scalar_kl_summand_nonneg ha hbpos

/--
Subadditivity of Shannon entropy for every finite joint probability law,
including laws with zero masses. The proof uses the support relation
`p(x,y) > 0 → pX(x) pY(y) > 0` to apply the weak Gibbs inequality to the
joint law and the product of its marginals.
-/
theorem shannonEntropy_joint_le_marginals
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab)
    (hp_sum : ∑ ab, p ab = 1) :
    shannonEntropy p ≤
      shannonEntropy (firstMarginal p) + shannonEntropy (secondMarginal p) := by
  let px := firstMarginal p
  let py := secondMarginal p
  have hpx_nonneg (a : α) : 0 ≤ px a := by
    dsimp [px, firstMarginal]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (a, b)
  have hpy_nonneg (b : β) : 0 ≤ py b := by
    dsimp [py, secondMarginal]
    exact Finset.sum_nonneg fun a _ => hp_nonneg (a, b)
  have hpx_sum : ∑ a, px a = 1 := by
    dsimp [px, firstMarginal]
    rw [← Fintype.sum_prod_type]
    exact hp_sum
  have hpy_sum : ∑ b, py b = 1 := by
    dsimp [py, secondMarginal]
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type]
    exact hp_sum
  have hq_nonneg (ab : α × β) : 0 ≤ px ab.1 * py ab.2 :=
    mul_nonneg (hpx_nonneg ab.1) (hpy_nonneg ab.2)
  have hq_sum : ∑ ab : α × β, px ab.1 * py ab.2 = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ a, ∑ b, px a * py b) =
          (∑ a, px a) * (∑ b, py b) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum]
      _ = 1 := by rw [hpx_sum, hpy_sum, one_mul]
  have hsupport (ab : α × β) : p ab = 0 ∨ 0 < px ab.1 * py ab.2 := by
    by_cases hp0 : p ab = 0
    · exact Or.inl hp0
    · have hp_pos : 0 < p ab := lt_of_le_of_ne (hp_nonneg ab) (Ne.symm hp0)
      have hpx_pos : 0 < px ab.1 := by
        dsimp [px, firstMarginal]
        have hle : p ab ≤ ∑ b, p (ab.1, b) :=
          Finset.single_le_sum (fun b _ => hp_nonneg (ab.1, b))
            (Finset.mem_univ ab.2)
        linarith
      have hpy_pos : 0 < py ab.2 := by
        dsimp [py, secondMarginal]
        have hle : p ab ≤ ∑ a, p (a, ab.2) :=
          Finset.single_le_sum (fun a _ => hp_nonneg (a, ab.2))
            (Finset.mem_univ ab.1)
        linarith
      exact Or.inr (mul_pos hpx_pos hpy_pos)
  have hmi_nonneg :
      0 ≤ ∑ ab : α × β, p ab * Real.log (p ab / (px ab.1 * py ab.2)) := by
    have hterms :
        0 ≤ ∑ ab : α × β,
          (p ab * Real.log (p ab / (px ab.1 * py ab.2)) -
            (p ab - px ab.1 * py ab.2)) :=
      Finset.sum_nonneg fun ab _ => scalar_kl_summand_nonneg_of_support
        (hp_nonneg ab) (hq_nonneg ab) (hsupport ab)
    have hdiff :
        ∑ ab : α × β, (p ab - px ab.1 * py ab.2) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
    rw [Finset.sum_sub_distrib, hdiff, sub_zero] at hterms
    exact hterms
  have hpoint (ab : α × β) :
      p ab * Real.log (p ab / (px ab.1 * py ab.2)) =
        p ab * Real.log (p ab) - p ab * Real.log (px ab.1) -
          p ab * Real.log (py ab.2) := by
    by_cases hp0 : p ab = 0
    · simp [hp0]
    have hp_pos : 0 < p ab := lt_of_le_of_ne (hp_nonneg ab) (Ne.symm hp0)
    have hq_pos : 0 < px ab.1 * py ab.2 := (hsupport ab).resolve_left hp0
    have hpx_pos : 0 < px ab.1 := pos_of_mul_pos_left hq_pos (hpy_nonneg ab.2)
    have hpy_pos : 0 < py ab.2 := pos_of_mul_pos_right hq_pos (hpx_nonneg ab.1)
    rw [Real.log_div hp_pos.ne' hq_pos.ne', Real.log_mul hpx_pos.ne' hpy_pos.ne']
    ring
  have hfirst :
      (∑ ab : α × β, p ab * Real.log (px ab.1)) =
        ∑ a, px a * Real.log (px a) := by
    simp only [Fintype.sum_prod_type]
    calc
      (∑ a, ∑ b, p (a, b) * Real.log (px a)) =
          ∑ a, (∑ b, p (a, b)) * Real.log (px a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_mul]
      _ = ∑ a, px a * Real.log (px a) := by
        simp [px, firstMarginal]
  have hsecond :
      (∑ ab : α × β, p ab * Real.log (py ab.2)) =
        ∑ b, py b * Real.log (py b) := by
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      (∑ b, ∑ a, p (a, b) * Real.log (py b)) =
          ∑ b, (∑ a, p (a, b)) * Real.log (py b) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← Finset.sum_mul]
      _ = ∑ b, py b * Real.log (py b) := by
        simp [py, secondMarginal]
  simp_rw [hpoint] at hmi_nonneg
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hfirst, hsecond] at hmi_nonneg
  unfold shannonEntropy
  linarith

/--
Finite Shannon chain rule: joint entropy is first-marginal entropy plus the
conditional entropy of the second coordinate. Zero-mass rows and cells are
handled by the totalized real logarithm and the support implication.
-/
theorem shannonEntropy_joint_eq_first_add_conditional
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab) :
    shannonEntropy p =
      shannonEntropy (firstMarginal p) + conditionalEntropySecond p := by
  let px := firstMarginal p
  have hpx_nonneg (a : α) : 0 ≤ px a := by
    dsimp [px, firstMarginal]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (a, b)
  have hsupport (ab : α × β) : p ab = 0 ∨ 0 < px ab.1 := by
    by_cases hp0 : p ab = 0
    · exact Or.inl hp0
    · have hp_pos : 0 < p ab := lt_of_le_of_ne (hp_nonneg ab) (Ne.symm hp0)
      have hle : p ab ≤ px ab.1 := by
        dsimp [px, firstMarginal]
        exact Finset.single_le_sum (fun b _ => hp_nonneg (ab.1, b))
          (Finset.mem_univ ab.2)
      exact Or.inr (lt_of_lt_of_le hp_pos hle)
  have hpoint (ab : α × β) :
      p ab * Real.log (p ab / px ab.1) =
        p ab * Real.log (p ab) - p ab * Real.log (px ab.1) := by
    by_cases hp0 : p ab = 0
    · simp [hp0]
    have hp_pos : 0 < p ab := lt_of_le_of_ne (hp_nonneg ab) (Ne.symm hp0)
    have hpx_pos : 0 < px ab.1 := (hsupport ab).resolve_left hp0
    rw [Real.log_div hp_pos.ne' hpx_pos.ne']
    ring
  have hfirst :
      (∑ ab : α × β, p ab * Real.log (px ab.1)) =
        ∑ a, px a * Real.log (px a) := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ a, ∑ b, p (a, b) * Real.log (px a)) =
          ∑ a, (∑ b, p (a, b)) * Real.log (px a) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_mul]
      _ = ∑ a, px a * Real.log (px a) := by
        simp [px, firstMarginal]
  have hratio :
      (∑ ab : α × β, p ab * Real.log (p ab / px ab.1)) =
        (∑ ab, p ab * Real.log (p ab)) - ∑ a, px a * Real.log (px a) := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, hfirst]
  unfold shannonEntropy conditionalEntropySecond
  dsimp [px] at hratio
  linarith

/-- Mutual information is the entropy of the second coordinate minus its conditional entropy. -/
theorem mutualInformation_eq_entropy_sub_conditional
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab) :
    mutualInformation p =
      shannonEntropy (secondMarginal p) - conditionalEntropySecond p := by
  unfold mutualInformation
  rw [shannonEntropy_joint_eq_first_add_conditional p hp_nonneg]
  ring

/-- Mutual information is nonnegative for a finite joint probability law. -/
theorem mutualInformation_nonneg
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab)
    (hp_sum : ∑ ab, p ab = 1) :
    0 ≤ mutualInformation p := by
  unfold mutualInformation
  linarith [shannonEntropy_joint_le_marginals p hp_nonneg hp_sum]

/-- Nonnegativity of mutual information for the reduced sign-block/medium-
residue law on the actual logarithmic window. -/
theorem taoSingleBlock_mutualInformation_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    0 ≤ mutualInformation (taoSingleBlockJointDistribution x omega epsilon H) := by
  apply mutualInformation_nonneg
  · exact taoSingleBlockJointDistribution_nonneg x omega epsilon H hwindow
  · exact taoSingleBlockJointDistribution_sum_eq_one x omega epsilon H hwindow

/-- Nonnegativity of mutual information for the reduced two-array λ-sign law. -/
theorem taoLiouvillePair_mutualInformation_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    0 ≤ mutualInformation
      (taoLiouvillePairJointDistribution x omega a epsilon H) := by
  apply mutualInformation_nonneg
  · exact taoLiouvillePairJointDistribution_nonneg
      x omega a epsilon H hwindow
  · exact taoLiouvillePairJointDistribution_sum_eq_one
      x omega a epsilon H hwindow

/-- At every finite cutoff, the auxiliary sign-block/all-primes-residue law has
nonnegative mutual information. -/
theorem liouvilleBlockResidue_mutualInformation_nonneg
    (N H : ℕ) (hN : 0 < N) :
    0 ≤ mutualInformation (liouvilleBlockResidueJointDistribution N H) := by
  apply mutualInformation_nonneg
  · exact liouvilleBlockResidueJoint_nonneg N H hN
  · exact liouvilleBlockResidueJoint_sum_eq_one N H hN


/-- The mutual information in a finite Tao split is nonnegative. -/
theorem taoLiouvillePairSplitPrefixLaw_mutualInformation_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    0 ≤ mutualInformation
      (taoLiouvillePairSplitPrefixLaw x omega a epsilon H q) := by
  apply mutualInformation_nonneg
  · intro ca
    exact taoLiouvillePairSplitPrefixLaw_nonneg
      x omega a epsilon H q hwindow ca
  · exact taoLiouvillePairSplitPrefixLaw_sum_eq_one
      x omega a epsilon H q hwindow



/-- The symmetric information identity, written as entropy of the first
coordinate minus its conditional entropy given the second. -/
theorem mutualInformation_eq_firstMarginalEntropy_sub_conditional
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab) :
    mutualInformation p =
      shannonEntropy (firstMarginal p) -
        conditionalEntropySecond (fun ba : β × α => p (ba.2, ba.1)) := by
  let pswap : β × α → ℝ := fun ba => p (ba.2, ba.1)
  have hswap_nonneg (ba : β × α) : 0 ≤ pswap ba := hp_nonneg (ba.2, ba.1)
  have hfirst : firstMarginal pswap = secondMarginal p := by
    funext b
    simp [pswap, firstMarginal, secondMarginal]
  have hentropy : shannonEntropy pswap = shannonEntropy p := by
    exact shannonEntropy_recode p (Equiv.prodComm α β)
  have hchain := shannonEntropy_joint_eq_first_add_conditional pswap hswap_nonneg
  rw [hfirst, hentropy] at hchain
  unfold mutualInformation
  linarith

/-- Re-encoding the conditioning coordinate by a finite equivalence preserves
conditional entropy exactly. This is the entropy-level consequence needed
when a residue variable is translated by a modular permutation. -/
theorem conditionalEntropySecond_recode_first
    {α γ β : Type*} [Fintype α] [Fintype γ] [Fintype β]
    (p : α × β → ℝ) (e : α ≃ γ) :
    conditionalEntropySecond (fun ab : γ × β => p (e.symm ab.1, ab.2)) =
      conditionalEntropySecond p := by
  let E : γ × β ≃ α × β := Equiv.prodCongr e.symm (Equiv.refl β)
  unfold conditionalEntropySecond firstMarginal
  apply congrArg Neg.neg
  exact Equiv.sum_comp E
    (fun ab : α × β =>
      p ab * Real.log (p ab / ∑ b, p (ab.1, b)))

/-- Re-encoding the value coordinate by a finite equivalence preserves
conditional entropy. -/
theorem conditionalEntropySecond_recode_second
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β → ℝ) (e : β ≃ γ) :
    conditionalEntropySecond (fun ag : α × γ => p (ag.1, e.symm ag.2)) =
      conditionalEntropySecond p := by
  let p' : α × γ → ℝ := fun ag => p (ag.1, e.symm ag.2)
  let E : α × γ ≃ α × β := Equiv.prodCongr (Equiv.refl α) e.symm
  have hfirst : firstMarginal p' = firstMarginal p := by
    funext a
    change (∑ c : γ, p (a, e.symm c)) = ∑ b : β, p (a, b)
    exact Equiv.sum_comp e.symm (fun b => p (a, b))
  unfold conditionalEntropySecond
  rw [hfirst]
  apply congrArg Neg.neg
  exact Equiv.sum_comp E
    (fun ab : α × β => p ab * Real.log (p ab / firstMarginal p ab.1))

/-- Conditional chain rule for a finite nonnegative triple law:
`H(A,B | C) = H(A | C) + H(B | C,A)`. -/
theorem conditionalEntropy_pair_eq_first_add_tail
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : γ × (α × β) → ℝ) (hp_nonneg : ∀ cab, 0 ≤ p cab) :
    conditionalEntropySecond p =
      conditionalEntropySecond
        (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b))) +
      conditionalEntropySecond
        (fun cab : (γ × α) × β => p (cab.1.1, (cab.1.2, cab.2))) := by
  let pCA : γ × α → ℝ := fun ca => ∑ b, p (ca.1, (ca.2, b))
  let pCAB : (γ × α) × β → ℝ := fun cab => p (cab.1.1, (cab.1.2, cab.2))
  have hpCA_nonneg (ca : γ × α) : 0 ≤ pCA ca := by
    dsimp [pCA]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hpCAB_nonneg (cab : (γ × α) × β) : 0 ≤ pCAB cab :=
    hp_nonneg (cab.1.1, (cab.1.2, cab.2))
  have hfirst : firstMarginal pCAB = pCA := by
    funext ca
    simp [pCAB, pCA, firstMarginal]
  have houter : firstMarginal pCA = firstMarginal p := by
    funext c
    simp only [firstMarginal, pCA]
    rw [Fintype.sum_prod_type]
  have hentropy : shannonEntropy pCAB = shannonEntropy p := by
    have h := shannonEntropy_recode pCAB (Equiv.prodAssoc γ α β)
    simpa [pCAB] using h.symm
  have hwhole := shannonEntropy_joint_eq_first_add_conditional p hp_nonneg
  have hprefix := shannonEntropy_joint_eq_first_add_conditional
    pCA hpCA_nonneg
  have htail := shannonEntropy_joint_eq_first_add_conditional
    pCAB hpCAB_nonneg
  rw [houter] at hprefix
  rw [hfirst, hentropy] at htail
  linarith

/-- Conditional subadditivity for a normalized finite triple law.  The proof
compares the joint law with the conditional product law
`p(C,A) p(C,B) / p(C)`.  Its relative entropy is nonnegative by the finite
Gibbs inequality above; no independence or positivity assumptions are hidden
in the statement, and zero-mass conditioning fibers are handled explicitly. -/
theorem conditionalEntropy_pair_le_sum
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : γ × (α × β) → ℝ)
    (hp_nonneg : ∀ cab, 0 ≤ p cab)
    (hp_sum : ∑ cab, p cab = 1) :
    conditionalEntropySecond p ≤
      conditionalEntropySecond (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b))) +
      conditionalEntropySecond (fun cb : γ × β => ∑ a, p (cb.1, (a, cb.2))) := by
  let pCA : γ × α → ℝ := fun ca => ∑ b, p (ca.1, (ca.2, b))
  let pCB : γ × β → ℝ := fun cb => ∑ a, p (cb.1, (a, cb.2))
  let pC : γ → ℝ := fun c => ∑ a, ∑ b, p (c, (a, b))
  let q : γ × (α × β) → ℝ := fun cab =>
    if pC cab.1 = 0 then 0 else
      pCA (cab.1, cab.2.1) * pCB (cab.1, cab.2.2) / pC cab.1
  have hpCA_nonneg (ca : γ × α) : 0 ≤ pCA ca := by
    dsimp [pCA]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hpCB_nonneg (cb : γ × β) : 0 ≤ pCB cb := by
    dsimp [pCB]
    exact Finset.sum_nonneg fun a _ => hp_nonneg (cb.1, (a, cb.2))
  have hpC_nonneg (c : γ) : 0 ≤ pC c := by
    dsimp [pC]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      hp_nonneg (c, (a, b))
  have hpC_eq_pCA (c : γ) : pC c = ∑ a, pCA (c, a) := by
    simp [pC, pCA, Fintype.sum_prod_type]
  have hpC_eq_pCB (c : γ) : pC c = ∑ b, pCB (c, b) := by
    dsimp [pC, pCB]
    rw [Finset.sum_comm]
  have hpC_sum : ∑ c, pC c = 1 := by
    calc
      ∑ c, pC c = ∑ cab : γ × (α × β), p cab := by
        simp only [pC, Fintype.sum_prod_type]
      _ = 1 := hp_sum
  have hq_nonneg (cab : γ × (α × β)) : 0 ≤ q cab := by
    dsimp [q]
    split_ifs with hc
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hpCA_nonneg (cab.1, cab.2.1))
        (hpCB_nonneg (cab.1, cab.2.2))) (hpC_nonneg cab.1)
  have hq_sum : ∑ cab : γ × (α × β), q cab = 1 := by
    simp only [Fintype.sum_prod_type]
    calc
      (∑ c, ∑ a, ∑ b, q (c, (a, b))) = ∑ c, pC c := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : pC c = 0
        · simp [q, hc]
        · have hcpos : 0 < pC c := lt_of_le_of_ne (hpC_nonneg c) (Ne.symm hc)
          have hleft : ∑ a, pCA (c, a) = pC c := (hpC_eq_pCA c).symm
          have hright : ∑ b, pCB (c, b) = pC c := (hpC_eq_pCB c).symm
          simp only [q, if_neg hc]
          have hproduct :
              (∑ a, ∑ b, pCA (c, a) * pCB (c, b)) =
                (∑ a, pCA (c, a)) * (∑ b, pCB (c, b)) := by
            calc
              (∑ a, ∑ b, pCA (c, a) * pCB (c, b)) =
                  ∑ a, pCA (c, a) * (∑ b, pCB (c, b)) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    rw [← Finset.mul_sum]
              _ = (∑ a, pCA (c, a)) * (∑ b, pCB (c, b)) := by
                    rw [Finset.sum_mul]
          calc
            (∑ a, ∑ b, pCA (c, a) * pCB (c, b) / pC c) =
                ((∑ a, pCA (c, a)) * (∑ b, pCB (c, b))) / pC c := by
                  calc
                    (∑ a, ∑ b,
                        pCA (c, a) * pCB (c, b) / pC c) =
                        (∑ a, ∑ b,
                          pCA (c, a) * pCB (c, b)) / pC c := by
                      simp_rw [div_eq_mul_inv]
                      calc
                        (∑ a, ∑ b,
                            pCA (c, a) * pCB (c, b) * (pC c)⁻¹) =
                            ∑ a, ((∑ b, pCA (c, a) * pCB (c, b)) *
                              (pC c)⁻¹) := by
                                apply Finset.sum_congr rfl
                                intro a _
                                rw [← Finset.sum_mul]
                        _ = (∑ a, ∑ b,
                            pCA (c, a) * pCB (c, b)) * (pC c)⁻¹ := by
                              rw [← Finset.sum_mul]
                    _ = _ := by rw [hproduct]
            _ = pC c := by
                  rw [hleft, hright]
                  field_simp [ne_of_gt hcpos]
      _ = 1 := hpC_sum
  have hsupport (cab : γ × (α × β)) : p cab = 0 ∨ 0 < q cab := by
    by_cases hp0 : p cab = 0
    · exact Or.inl hp0
    · have hpos : 0 < p cab := lt_of_le_of_ne (hp_nonneg cab) (Ne.symm hp0)
      have hca : p cab ≤ pCA (cab.1, cab.2.1) := by
        dsimp [pCA]
        exact Finset.single_le_sum (fun b _ => hp_nonneg (cab.1, (cab.2.1, b)))
          (Finset.mem_univ cab.2.2)
      have hcb : p cab ≤ pCB (cab.1, cab.2.2) := by
        dsimp [pCB]
        exact Finset.single_le_sum (fun a _ => hp_nonneg (cab.1, (a, cab.2.2)))
          (Finset.mem_univ cab.2.1)
      have hc : p cab ≤ pC cab.1 := by
        rw [hpC_eq_pCA cab.1]
        exact le_trans hca (Finset.single_le_sum
          (fun a _ => hpCA_nonneg (cab.1, a)) (Finset.mem_univ cab.2.1))
      have hpc : 0 < pC cab.1 := lt_of_lt_of_le hpos hc
      have hqpos : 0 < q cab := by
        dsimp [q]
        rw [if_neg hpc.ne']
        exact div_pos (mul_pos (lt_of_lt_of_le hpos hca)
          (lt_of_lt_of_le hpos hcb)) hpc
      exact Or.inr hqpos
  have hkl_nonneg :
      0 ≤ ∑ cab : γ × (α × β),
        (p cab * Real.log (p cab / q cab) - (p cab - q cab)) := by
    exact Finset.sum_nonneg fun cab _ => scalar_kl_summand_nonneg_of_support
      (hp_nonneg cab) (hq_nonneg cab) (hsupport cab)
  have hdiff : ∑ cab : γ × (α × β), (p cab - q cab) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  rw [Finset.sum_sub_distrib, hdiff, sub_zero] at hkl_nonneg
  have hpoint (cab : γ × (α × β)) :
      p cab * Real.log (p cab / q cab) =
        p cab * Real.log (p cab) + p cab * Real.log (pC cab.1) -
          p cab * Real.log (pCA (cab.1, cab.2.1)) -
          p cab * Real.log (pCB (cab.1, cab.2.2)) := by
    by_cases hp0 : p cab = 0
    · simp [hp0]
    have hpos : 0 < p cab := lt_of_le_of_ne (hp_nonneg cab) (Ne.symm hp0)
    have hca_le : p cab ≤ pCA (cab.1, cab.2.1) := by
      dsimp [pCA]
      exact Finset.single_le_sum
        (fun b _ => hp_nonneg (cab.1, (cab.2.1, b))) (Finset.mem_univ cab.2.2)
    have hcb_le : p cab ≤ pCB (cab.1, cab.2.2) := by
      dsimp [pCB]
      exact Finset.single_le_sum
        (fun a _ => hp_nonneg (cab.1, (a, cab.2.2))) (Finset.mem_univ cab.2.1)
    have hca : 0 < pCA (cab.1, cab.2.1) := lt_of_lt_of_le hpos hca_le
    have hcb : 0 < pCB (cab.1, cab.2.2) := lt_of_lt_of_le hpos hcb_le
    have hc : 0 < pC cab.1 := lt_of_lt_of_le hpos (by
      rw [hpC_eq_pCA cab.1]
      exact le_trans hca_le (Finset.single_le_sum
        (fun a _ => hpCA_nonneg (cab.1, a)) (Finset.mem_univ cab.2.1)))
    have hq : q cab = pCA (cab.1, cab.2.1) * pCB (cab.1, cab.2.2) / pC cab.1 := by
      simp [q, hc.ne']
    have hlog :
        Real.log (p cab /
          (pCA (cab.1, cab.2.1) * pCB (cab.1, cab.2.2) / pC cab.1)) =
          Real.log (p cab) + Real.log (pC cab.1) -
            Real.log (pCA (cab.1, cab.2.1)) -
            Real.log (pCB (cab.1, cab.2.2)) := by
      calc
        Real.log (p cab /
            (pCA (cab.1, cab.2.1) * pCB (cab.1, cab.2.2) / pC cab.1)) =
            Real.log (p cab) -
              Real.log (pCA (cab.1, cab.2.1) * pCB (cab.1, cab.2.2) /
                pC cab.1) := by
                  exact Real.log_div hpos.ne'
                    (div_ne_zero (mul_ne_zero hca.ne' hcb.ne') hc.ne')
        _ = Real.log (p cab) -
              (Real.log (pCA (cab.1, cab.2.1) * pCB (cab.1, cab.2.2)) -
                Real.log (pC cab.1)) := by
                  rw [Real.log_div (mul_ne_zero hca.ne' hcb.ne') hc.ne']
        _ = Real.log (p cab) + Real.log (pC cab.1) -
              Real.log (pCA (cab.1, cab.2.1)) -
              Real.log (pCB (cab.1, cab.2.2)) := by
                  rw [Real.log_mul hca.ne' hcb.ne']
                  ring
    rw [hq, hlog]
    ring
  simp_rw [hpoint] at hkl_nonneg
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hkl_nonneg
  have hfirst :
      (∑ cab : γ × (α × β), p cab * Real.log
        (pCA (cab.1, cab.2.1))) =
      ∑ ca : γ × α, pCA ca * Real.log (pCA ca) := by
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ b, p (c, (a, b)) * Real.log (pCA (c, a))) =
      (∑ b, p (c, (a, b))) * Real.log (pCA (c, a))
    rw [Finset.sum_mul]
  have hsecond :
      (∑ cab : γ × (α × β), p cab * Real.log
        (pCB (cab.1, cab.2.2))) =
      ∑ cb : γ × β, pCB cb * Real.log (pCB cb) := by
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    conv_lhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, p (c, (a, b)) * Real.log (pCB (c, b))) =
      (∑ a, p (c, (a, b))) * Real.log (pCB (c, b))
    rw [Finset.sum_mul]
  have hcond :
      (∑ cab : γ × (α × β), p cab * Real.log (pC cab.1)) =
        ∑ c, pC c * Real.log (pC c) := by
    conv_lhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    conv_lhs => rw [Fintype.sum_prod_type]
    calc
      (∑ a, ∑ b, p (c, (a, b)) * Real.log (pC c)) =
          (∑ a, ∑ b, p (c, (a, b))) * Real.log (pC c) := by
            calc
              (∑ a, ∑ b, p (c, (a, b)) * Real.log (pC c)) =
                  ∑ a, (∑ b, p (c, (a, b))) * Real.log (pC c) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    rw [Finset.sum_mul]
              _ = (∑ a, ∑ b, p (c, (a, b))) * Real.log (pC c) := by
                    rw [Finset.sum_mul]
      _ = pC c * Real.log (pC c) := rfl
  rw [hfirst, hsecond, hcond] at hkl_nonneg
  have hgap_nonneg :
      0 ≤ shannonEntropy pCA + shannonEntropy pCB -
        shannonEntropy p - shannonEntropy pC := by
    unfold shannonEntropy
    linarith
  let pCAB : (γ × α) × β → ℝ :=
    fun cab => p (cab.1.1, (cab.1.2, cab.2))
  have hpCAB_nonneg (cab : (γ × α) × β) : 0 ≤ pCAB cab :=
    hp_nonneg (cab.1.1, (cab.1.2, cab.2))
  have hfirstCAB : firstMarginal pCAB = pCA := by
    funext ca
    simp [pCAB, pCA, firstMarginal]
  have hfirstCB : firstMarginal pCB = pC := by
    funext c
    change (∑ b, ∑ a, p (c, (a, b))) =
      ∑ a, ∑ b, p (c, (a, b))
    exact Finset.sum_comm
  have hCABentropy : shannonEntropy pCAB = shannonEntropy p := by
    have h := shannonEntropy_recode pCAB (Equiv.prodAssoc γ α β)
    simpa [pCAB] using h.symm
  have hchainCAB := shannonEntropy_joint_eq_first_add_conditional
    pCAB hpCAB_nonneg
  have hchainCB := shannonEntropy_joint_eq_first_add_conditional
    pCB hpCB_nonneg
  rw [hfirstCAB] at hchainCAB
  rw [hfirstCB] at hchainCB
  have hconditional_gap :
      conditionalEntropySecond pCB - conditionalEntropySecond pCAB =
        shannonEntropy pCA + shannonEntropy pCB -
          shannonEntropy p - shannonEntropy pC := by
    linarith [hchainCAB, hchainCB, hCABentropy]
  have hconditional_le :
      conditionalEntropySecond pCAB ≤ conditionalEntropySecond pCB := by
    linarith [hgap_nonneg, hconditional_gap]
  have hchain := conditionalEntropy_pair_eq_first_add_tail p hp_nonneg
  linarith [hchain, hconditional_le]

/-- Conditional entropy is nonnegative for a finite nonnegative joint mass. -/
theorem conditionalEntropySecond_nonneg
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab) :
    0 ≤ conditionalEntropySecond p := by
  let px := firstMarginal p
  have hpx_nonneg (a : α) : 0 ≤ px a := by
    dsimp [px, firstMarginal]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (a, b)
  have hratio_nonpos (ab : α × β) :
      p ab * Real.log (p ab / px ab.1) ≤ 0 := by
    by_cases hp0 : p ab = 0
    · simp [hp0]
    have hp_pos : 0 < p ab := lt_of_le_of_ne (hp_nonneg ab) (Ne.symm hp0)
    have hle : p ab ≤ px ab.1 := by
      dsimp [px, firstMarginal]
      exact Finset.single_le_sum (fun b _ => hp_nonneg (ab.1, b))
        (Finset.mem_univ ab.2)
    have hpx_pos : 0 < px ab.1 := lt_of_lt_of_le hp_pos hle
    have hratio_le : p ab / px ab.1 ≤ 1 := (div_le_one₀ hpx_pos).2 hle
    exact mul_nonpos_of_nonneg_of_nonpos (hp_nonneg ab)
      (Real.log_nonpos (div_nonneg (hp_nonneg ab) (hpx_nonneg ab.1)) hratio_le)
  have hsum :
      (∑ ab : α × β, p ab * Real.log (p ab / px ab.1)) ≤ 0 :=
    Finset.sum_nonpos fun ab _ => hratio_nonpos ab
  unfold conditionalEntropySecond
  dsimp [px] at hsum
  exact neg_nonneg.mpr hsum


/-- Mutual information of a finite joint law is bounded by the entropy of its
second coordinate. This is the finite chain-rule consequence that supplies
the initial entropy budget in Tao's decrement argument. -/
theorem mutualInformation_le_secondMarginalEntropy
    {α β : Type*} [Fintype α] [Fintype β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab) :
    mutualInformation p ≤ shannonEntropy (secondMarginal p) := by
  rw [mutualInformation_eq_entropy_sub_conditional p hp_nonneg]
  have hconditional := conditionalEntropySecond_nonneg p hp_nonneg
  linarith

/--
The entropy of any finite probability law, including laws with zero masses,
is bounded by the logarithm of the alphabet size. The proof compares the law
with the uniform distribution using the weak finite Gibbs inequality.
-/
theorem shannonEntropy_le_log_card
    {α : Type*} [Fintype α] [Nonempty α]
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) :
    shannonEntropy p ≤ Real.log (Fintype.card α : ℝ) := by
  let cardReal : ℝ := Fintype.card α
  let uniform : α → ℝ := fun _ => cardReal⁻¹
  have hcard_pos : 0 < cardReal := by
    dsimp [cardReal]
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›
  have huniform_pos (a : α) : 0 < uniform a := by
    dsimp [uniform]
    exact inv_pos.mpr hcard_pos
  have huniform_sum : ∑ a, uniform a = 1 := by
    simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [cardReal]
    field_simp [ne_of_gt (show (0 : ℝ) < Fintype.card α by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty α›)]
  have hlog_uniform : Real.log (cardReal⁻¹) = -Real.log cardReal := by
    exact Real.log_inv cardReal
  have hkl_nonneg :
      0 ≤ ∑ a, p a * Real.log (p a / uniform a) := by
    have hterms :
        0 ≤ ∑ a, (p a * Real.log (p a / uniform a) - (p a - uniform a)) :=
      Finset.sum_nonneg fun a _ => scalar_kl_summand_nonneg
        (hp_nonneg a) (huniform_pos a)
    have hdiff : ∑ a, (p a - uniform a) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, huniform_sum, sub_self]
    rw [Finset.sum_sub_distrib, hdiff, sub_zero] at hterms
    exact hterms
  have hpoint (a : α) :
      p a * Real.log (p a / uniform a) =
        p a * Real.log (p a) + p a * Real.log cardReal := by
    by_cases ha0 : p a = 0
    · simp [ha0]
    have ha_pos : 0 < p a := lt_of_le_of_ne (hp_nonneg a) (Ne.symm ha0)
    rw [Real.log_div ha_pos.ne' (ne_of_gt (huniform_pos a))]
    rw [show uniform a = cardReal⁻¹ by rfl, hlog_uniform]
    ring
  simp_rw [hpoint] at hkl_nonneg
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul] at hkl_nonneg
  unfold shannonEntropy
  linarith

/-- For a normalized finite joint law, mutual information is at most the
logarithm of the alphabet size of its second coordinate. -/
theorem mutualInformation_le_log_card_second
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (p : α × β → ℝ) (hp_nonneg : ∀ ab, 0 ≤ p ab)
    (hp_sum : ∑ ab, p ab = 1) :
    mutualInformation p ≤ Real.log (Fintype.card β : ℝ) := by
  have hsecond_nonneg (b : β) : 0 ≤ secondMarginal p b := by
    unfold secondMarginal
    exact Finset.sum_nonneg fun a _ => hp_nonneg (a, b)
  have hsecond_sum : ∑ b, secondMarginal p b = 1 := by
    calc
      ∑ b, secondMarginal p b = ∑ ab, p ab := by
        unfold secondMarginal
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      _ = 1 := hp_sum
  have hsecond_entropy := shannonEntropy_le_log_card
    (secondMarginal p) hsecond_nonneg hsecond_sum
  exact (mutualInformation_le_secondMarginalEntropy p hp_nonneg).trans
    hsecond_entropy

/-- An `H`-coordinate Boolean block has entropy at most `H * log 2`. -/
theorem shannonEntropy_booleanBlock_le
    (H : ℕ) (p : (Fin H → Bool) → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1) :
    shannonEntropy p ≤ (H : ℝ) * Real.log 2 := by
  have hcard_bound := shannonEntropy_le_log_card p hp_nonneg hp_sum
  have hcard : Fintype.card (Fin H → Bool) = 2 ^ H := by simp
  rw [hcard] at hcard_bound
  have hlog : Real.log ((2 ^ H : ℕ) : ℝ) = (H : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hlog] at hcard_bound
  exact hcard_bound

/-- Entropy of the actual empirical `H`-bit Liouville block is at most `H log 2`. -/
theorem liouvilleBlockEntropy_le
    (N H : ℕ) (hN : 0 < N) :
    shannonEntropy (liouvilleBlockDistribution N H) ≤ (H : ℝ) * Real.log 2 := by
  apply shannonEntropy_booleanBlock_le H
    (liouvilleBlockDistribution N H)
    (liouvilleBlockDistribution_nonneg N H hN)
  exact liouvilleBlockDistribution_sum_eq_one N H hN

/--
The pair `(X_H,Y_H)` has at most `2^H P_H` states, giving the finite entropy
bound `H log 2 + log P_H` without any prime number theorem estimate.
-/
theorem liouvilleBlockResidueJointEntropy_le
    (N H : ℕ) (hN : 0 < N) :
    shannonEntropy (liouvilleBlockResidueJointDistribution N H) ≤
      (H : ℝ) * Real.log 2 + Real.log (liouvillePrimeModulus H : ℝ) := by
  have hP : 0 < liouvillePrimeModulus H := liouvillePrimeModulus_pos H
  have hnonempty : Nonempty ((Fin H → Bool) × Fin (liouvillePrimeModulus H)) :=
    ⟨(fun _ => false, ⟨0, by omega⟩)⟩
  have hbound := @shannonEntropy_le_log_card
    ((Fin H → Bool) × Fin (liouvillePrimeModulus H)) inferInstance hnonempty
    (liouvilleBlockResidueJointDistribution N H)
    (liouvilleBlockResidueJoint_nonneg N H hN)
    (liouvilleBlockResidueJoint_sum_eq_one N H hN)
  have hcard :
      Fintype.card ((Fin H → Bool) × Fin (liouvillePrimeModulus H)) =
        2 ^ H * liouvillePrimeModulus H := by simp
  have hcard_cast :
      (Fintype.card ((Fin H → Bool) × Fin (liouvillePrimeModulus H)) : ℝ) =
        (2 : ℝ) ^ H * (liouvillePrimeModulus H : ℝ) := by
    rw [hcard]
    norm_cast
  have hlog_product :
      Real.log ((2 : ℝ) ^ H * (liouvillePrimeModulus H : ℝ)) =
        (H : ℝ) * Real.log 2 + Real.log (liouvillePrimeModulus H : ℝ) := by
    have hP_real : 0 < (liouvillePrimeModulus H : ℝ) := by exact_mod_cast hP
    rw [Real.log_mul (by positivity) hP_real.ne', Real.log_pow]
  rw [hcard_cast, hlog_product] at hbound
  exact hbound

/-- Entropy bound for the reduced sign-block/medium-residue finite law. -/
theorem taoSingleBlockJointEntropy_le
    (x : ℝ) (omega : ℝ → ℝ) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (taoSingleBlockJointDistribution x omega epsilon H) ≤
      (H : ℝ) * Real.log 2 +
        Real.log (taoMediumPrimeModulus epsilon H : ℝ) := by
  have hP := taoMediumPrimeModulus_pos epsilon H
  have hnonempty : Nonempty
      ((Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H)) :=
    ⟨(fun _ => false, ⟨0, by omega⟩)⟩
  have hbound := @shannonEntropy_le_log_card
    ((Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H)) inferInstance
    hnonempty (taoSingleBlockJointDistribution x omega epsilon H)
    (taoSingleBlockJointDistribution_nonneg x omega epsilon H hwindow)
    (taoSingleBlockJointDistribution_sum_eq_one x omega epsilon H hwindow)
  have hcard :
      Fintype.card ((Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H)) =
        2 ^ H * taoMediumPrimeModulus epsilon H := by simp
  have hcard_cast :
      (Fintype.card ((Fin H → Bool) × Fin (taoMediumPrimeModulus epsilon H)) : ℝ) =
        (2 : ℝ) ^ H * (taoMediumPrimeModulus epsilon H : ℝ) := by
    rw [hcard]
    norm_cast
  have hlog_product :
      Real.log ((2 : ℝ) ^ H * (taoMediumPrimeModulus epsilon H : ℝ)) =
        (H : ℝ) * Real.log 2 +
          Real.log (taoMediumPrimeModulus epsilon H : ℝ) := by
    have hP_real : 0 < (taoMediumPrimeModulus epsilon H : ℝ) := by
      exact_mod_cast hP
    rw [Real.log_mul (by positivity) hP_real.ne', Real.log_pow]
  rw [hcard_cast, hlog_product] at hbound
  exact hbound

/-- Entropy bound for Tao's two-array λ-specialized law. Each block coordinate
has at most four values, and the graph variable has `P_H` values. -/
theorem taoLiouvillePairJointEntropy_le
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (taoLiouvillePairJointDistribution x omega a epsilon H) ≤
      (2 * (H : ℝ)) * Real.log 2 +
        Real.log (taoMediumPrimeModulus epsilon H : ℝ) := by
  have hP := taoMediumPrimeModulus_pos epsilon H
  have hnonempty : Nonempty
      ((Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :=
    ⟨(fun _ => (false, false), ⟨0, by omega⟩)⟩
  have hbound := @shannonEntropy_le_log_card
    ((Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) inferInstance
    hnonempty (taoLiouvillePairJointDistribution x omega a epsilon H)
    (taoLiouvillePairJointDistribution_nonneg x omega a epsilon H hwindow)
    (taoLiouvillePairJointDistribution_sum_eq_one x omega a epsilon H hwindow)
  have hcard :
      Fintype.card ((Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) =
        4 ^ H * taoMediumPrimeModulus epsilon H := by simp
  have hcard_cast :
      (Fintype.card ((Fin H → Bool × Bool) ×
        Fin (taoMediumPrimeModulus epsilon H)) : ℝ) =
        (4 : ℝ) ^ H * (taoMediumPrimeModulus epsilon H : ℝ) := by
    rw [hcard]
    norm_cast
  have hlog_product :
      Real.log ((4 : ℝ) ^ H * (taoMediumPrimeModulus epsilon H : ℝ)) =
        (2 * (H : ℝ)) * Real.log 2 +
          Real.log (taoMediumPrimeModulus epsilon H : ℝ) := by
    have hP_real : 0 < (taoMediumPrimeModulus epsilon H : ℝ) := by
      exact_mod_cast hP
    rw [Real.log_mul (by positivity) hP_real.ne', Real.log_pow]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hcard_cast, hlog_product] at hbound
  exact hbound

/-- Entropy of Tao's medium-prime residue is at most `H log 4` when
`ε² ≤ 1`. The alphabet estimate follows from the native Mathlib primorial
bound, not an assumed prime number theorem. -/
theorem taoLiouvillePairResidueEntropy_le
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (secondMarginal
      (taoLiouvillePairJointDistribution x omega a epsilon H)) ≤
        (H : ℝ) * Real.log 4 := by
  let p := taoLiouvillePairJointDistribution x omega a epsilon H
  have hp_nonneg (state) : 0 ≤ p state :=
    taoLiouvillePairJointDistribution_nonneg x omega a epsilon H hwindow state
  have hp_sum : ∑ state, p state = 1 :=
    taoLiouvillePairJointDistribution_sum_eq_one x omega a epsilon H hwindow
  have hres_nonneg (r : Fin (taoMediumPrimeModulus epsilon H)) :
      0 ≤ secondMarginal p r := by
    unfold secondMarginal
    exact Finset.sum_nonneg fun block _ => hp_nonneg (block, r)
  have hres_sum :
      ∑ r : Fin (taoMediumPrimeModulus epsilon H), secondMarginal p r = 1 := by
    calc
      ∑ r, secondMarginal p r = ∑ state, p state := by
        unfold secondMarginal
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      _ = 1 := hp_sum
  letI : Nonempty (Fin (taoMediumPrimeModulus epsilon H)) :=
    ⟨⟨0, taoMediumPrimeModulus_pos epsilon H⟩⟩
  have hcard := shannonEntropy_le_log_card
    (secondMarginal p) hres_nonneg hres_sum
  have hmod := taoMediumPrimeModulus_le_four_pow epsilon H hepsilon
  have hmod_real : (taoMediumPrimeModulus epsilon H : ℝ) ≤ (4 : ℝ) ^ H := by
    exact_mod_cast hmod
  have hlog : Real.log (taoMediumPrimeModulus epsilon H : ℝ) ≤
      (H : ℝ) * Real.log 4 := by
    calc
      Real.log (taoMediumPrimeModulus epsilon H : ℝ) ≤
          Real.log ((4 : ℝ) ^ H) :=
        Real.log_le_log (by exact_mod_cast taoMediumPrimeModulus_pos epsilon H)
          hmod_real
      _ = (H : ℝ) * Real.log 4 := by rw [Real.log_pow]
  have hlog' : Real.log (Fintype.card
      (Fin (taoMediumPrimeModulus epsilon H)) : ℝ) ≤
        (H : ℝ) * Real.log 4 := by
    simpa using hlog
  exact hcard.trans hlog'

/-- Sharpen the medium-residue entropy budget to its true band scale
`⌊ε² H⌋ log 4`, retaining the small parameter instead of replacing it by the
coarser `H log 4` estimate. -/
theorem taoLiouvillePairResidueEntropy_le_scaled
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (secondMarginal
      (taoLiouvillePairJointDistribution x omega a epsilon H)) ≤
        (Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 := by
  let p := taoLiouvillePairJointDistribution x omega a epsilon H
  have hp_nonneg (state) : 0 ≤ p state :=
    taoLiouvillePairJointDistribution_nonneg x omega a epsilon H hwindow state
  have hp_sum : ∑ state, p state = 1 :=
    taoLiouvillePairJointDistribution_sum_eq_one x omega a epsilon H hwindow
  have hres_nonneg (r : Fin (taoMediumPrimeModulus epsilon H)) :
      0 ≤ secondMarginal p r := by
    unfold secondMarginal
    exact Finset.sum_nonneg fun block _ => hp_nonneg (block, r)
  have hres_sum :
      ∑ r : Fin (taoMediumPrimeModulus epsilon H), secondMarginal p r = 1 := by
    calc
      ∑ r, secondMarginal p r = ∑ state, p state := by
        unfold secondMarginal
        rw [Finset.sum_comm, ← Fintype.sum_prod_type]
      _ = 1 := hp_sum
  letI : Nonempty (Fin (taoMediumPrimeModulus epsilon H)) :=
    ⟨⟨0, taoMediumPrimeModulus_pos epsilon H⟩⟩
  have hcard := shannonEntropy_le_log_card
    (secondMarginal p) hres_nonneg hres_sum
  have hmod := taoMediumPrimeModulus_le_scaled_four_pow epsilon H
  have hmod_real : (taoMediumPrimeModulus epsilon H : ℝ) ≤
      (4 : ℝ) ^ Nat.floor (epsilon ^ 2 * (H : ℝ)) := by
    exact_mod_cast hmod
  have hlog : Real.log (taoMediumPrimeModulus epsilon H : ℝ) ≤
      (Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 := by
    calc
      Real.log (taoMediumPrimeModulus epsilon H : ℝ) ≤
          Real.log ((4 : ℝ) ^ Nat.floor (epsilon ^ 2 * (H : ℝ))) :=
        Real.log_le_log (by exact_mod_cast taoMediumPrimeModulus_pos epsilon H)
          hmod_real
      _ = (Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 := by
        rw [Real.log_pow]
  have hlog' : Real.log (Fintype.card
      (Fin (taoMediumPrimeModulus epsilon H)) : ℝ) ≤
        (Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 := by
    simpa using hlog
  exact hcard.trans hlog'

/-- Entropy per coordinate of the sign-block marginal, indexed by positive
block lengths as `j ↦ (j+1)`. -/
def taoLiouvillePairEntropyRate (x : ℝ) (omega : ℝ → ℝ)
    (a : ℕ+) (epsilon : ℝ) (j : ℕ) : ℝ :=
  shannonEntropy (taoLiouvillePairBlockDistribution
    x omega a epsilon (j + 1)) / (j + 1 : ℝ)

/-- The actual finite entropy-rate potential is nonnegative. -/
theorem taoLiouvillePairEntropyRate_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (j : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    0 ≤ taoLiouvillePairEntropyRate x omega a epsilon j := by
  have hmass := taoLiouvillePairBlockDistribution_nonneg
    x omega a epsilon (j + 1) hwindow
  have hsum := taoLiouvillePairBlockDistribution_sum_eq_one
    x omega a epsilon (j + 1) hwindow
  have hentropy := shannonEntropy_nonneg_of_probability _ hmass hsum
  have hdenom : 0 < (j + 1 : ℝ) := by exact_mod_cast Nat.succ_pos j
  exact div_nonneg hentropy hdenom.le

/-- The actual finite entropy-rate potential has the Tao sign alphabet bound
`H(X_H)/H ≤ log 4 = 2 log 2`, uniformly in the block length. -/
theorem taoLiouvillePairEntropyRate_le_two_log_two
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (j : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    taoLiouvillePairEntropyRate x omega a epsilon j ≤ 2 * Real.log 2 := by
  let H := j + 1
  let blockLaw := taoLiouvillePairBlockDistribution x omega a epsilon H
  have hnonempty : Nonempty (Fin H → Bool × Bool) :=
    ⟨fun _ => (false, false)⟩
  have hnonneg (block : Fin H → Bool × Bool) : 0 ≤ blockLaw block := by
    exact taoLiouvillePairBlockDistribution_nonneg x omega a epsilon H hwindow block
  have hsum : ∑ block, blockLaw block = 1 :=
    taoLiouvillePairBlockDistribution_sum_eq_one x omega a epsilon H hwindow
  have hbound := shannonEntropy_le_log_card blockLaw hnonneg hsum
  have hcard : Fintype.card (Fin H → Bool × Bool) = 4 ^ H := by simp
  have hcard_cast :
      (Fintype.card (Fin H → Bool × Bool) : ℝ) = (4 : ℝ) ^ H := by
    rw [hcard]
    norm_cast
  have hlog : Real.log ((4 : ℝ) ^ H) =
      (2 * (H : ℝ)) * Real.log 2 := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [hcard_cast, hlog] at hbound
  have hdenom : 0 < (H : ℝ) := by
    dsimp [H]
    exact_mod_cast Nat.succ_pos j
  have hdiv := div_le_div_of_nonneg_right hbound hdenom.le
  have hcancel : ((2 * (H : ℝ)) * Real.log 2) / (H : ℝ) =
      2 * Real.log 2 := by
    field_simp [ne_of_gt hdenom]
  simpa [taoLiouvillePairEntropyRate, H, blockLaw] using
    hdiv.trans_eq hcancel

/-- The mutual information between the reduced Liouville block and Tao's
medium-prime residue is at most the entropy of that residue, hence at most the
logarithm of its finite alphabet size. This gives an explicit finite
information budget; it does not assert that the information is small. -/
theorem taoLiouvillePairMutualInformation_le_log_modulus
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    mutualInformation
        (taoLiouvillePairJointDistribution x omega a epsilon H) ≤
      Real.log (taoMediumPrimeModulus epsilon H : ℝ) := by
  have hmod : 0 < taoMediumPrimeModulus epsilon H :=
    taoMediumPrimeModulus_pos epsilon H
  letI : Nonempty (Fin (taoMediumPrimeModulus epsilon H)) :=
    ⟨⟨0, hmod⟩⟩
  have h := mutualInformation_le_log_card_second
    (taoLiouvillePairJointDistribution x omega a epsilon H)
    (taoLiouvillePairJointDistribution_nonneg x omega a epsilon H hwindow)
    (taoLiouvillePairJointDistribution_sum_eq_one x omega a epsilon H hwindow)
  simpa using h

/-- The same finite information budget applies to every shifted sample law. -/
theorem taoLiouvillePairShiftedMutualInformation_le_log_modulus
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H h : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    mutualInformation
        (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h) ≤
      Real.log (taoMediumPrimeModulus epsilon H : ℝ) := by
  have hmod : 0 < taoMediumPrimeModulus epsilon H :=
    taoMediumPrimeModulus_pos epsilon H
  letI : Nonempty (Fin (taoMediumPrimeModulus epsilon H)) :=
    ⟨⟨0, hmod⟩⟩
  have h := mutualInformation_le_log_card_second
    (taoLiouvillePairShiftedJointDistribution x omega a epsilon H h)
    (taoLiouvillePairShiftedJointDistribution_nonneg
      x omega a epsilon H h hwindow)
    (taoLiouvillePairShiftedJointDistribution_sum_eq_one
      x omega a epsilon H h hwindow)
  simpa using h

/-- The finite telescoping principle: local decreases of a potential bound the
sum of all decrements by the total drop in that potential. -/
theorem telescoping_decrements_le_potential_drop
    (n : ℕ) (potential decrement : ℕ → ℝ)
    (step_decrement : ∀ j, potential (j + 1) ≤ potential j - decrement j) :
    (∑ j ∈ Finset.range n, decrement j) ≤ potential 0 - potential n := by
  have htel : ∀ m, (∑ j ∈ Finset.range m, decrement j) ≤ potential 0 - potential m := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        calc
          (∑ j ∈ Finset.range n, decrement j) + decrement n ≤
              (potential 0 - potential n) + decrement n :=
            by linarith [ih]
          _ ≤ potential 0 - potential (n + 1) := by
            linarith [step_decrement n]
  exact htel n

/-- Telescoping potential decrements have total size at most the initial budget. -/
theorem finite_decrement_budget
    (n : ℕ) (potential decrement : ℕ → ℝ)
    (budget : ℝ) (potential_start_le : potential 0 ≤ budget)
    (potential_end_nonneg : 0 ≤ potential n)
    (step_decrement : ∀ j, potential (j + 1) ≤ potential j - decrement j) :
    (∑ j ∈ Finset.range n, decrement j) ≤ budget := by
  calc
    (∑ j ∈ Finset.range n, decrement j) ≤ potential 0 - potential n :=
      telescoping_decrements_le_potential_drop n potential decrement step_decrement
    _ ≤ budget := by linarith

/-- If proposed decrements exceed the available budget, some scale is good. -/
theorem exists_scale_with_small_decrement
    {n : ℕ} (hn : 0 < n) (potential decrement : ℕ → ℝ)
    (budget : ℝ) (potential_start_le : potential 0 ≤ budget)
    (potential_end_nonneg : 0 ≤ potential n)
    (step_decrement : ∀ j, potential (j + 1) ≤ potential j - decrement j)
    (threshold : ℝ) (threshold_total_gt_budget : budget < (n : ℝ) * threshold) :
    ∃ j ∈ Finset.range n, decrement j ≤ threshold := by
  by_contra hnone
  have hlarge : ∀ j ∈ Finset.range n, threshold < decrement j := by
    intro j hj
    by_contra hnot
    exact hnone ⟨j, hj, not_lt.mp hnot⟩
  have hsum :
      (∑ j ∈ Finset.range n, threshold) <
        ∑ j ∈ Finset.range n, decrement j := by
    refine Finset.sum_lt_sum (fun j hj => le_of_lt (hlarge j hj)) ?_
    exact ⟨0, Finset.mem_range.mpr hn, hlarge 0 (Finset.mem_range.mpr hn)⟩
  have hconst : (∑ j ∈ Finset.range n, threshold) = (n : ℝ) * threshold := by
    simp
  have hbudget := finite_decrement_budget n potential decrement budget potential_start_le
    potential_end_nonneg step_decrement
  linarith

/-- A finite multiscale entropy-rate inequality bounds accumulated mutual
information by the endpoint entropy-rate drop and the total translation error.
This is the telescoping step after the paper's approximate-subadditivity
estimate has been supplied. -/
theorem mutualInformation_sum_le_entropy_rate_drop
    (n : ℕ) (entropyRate mutualInformation translationError : ℕ → ℝ)
    (step_estimate : ∀ j,
      entropyRate (j + 1) ≤ entropyRate j - mutualInformation j +
        translationError j) :
    (∑ j ∈ Finset.range n, mutualInformation j) ≤
      entropyRate 0 - entropyRate n +
        ∑ j ∈ Finset.range n, translationError j := by
  have htel := telescoping_decrements_le_potential_drop n entropyRate
    (fun j => mutualInformation j - translationError j) (by
      intro j
      linarith [step_estimate j])
  have hsum :
      (∑ j ∈ Finset.range n,
        (mutualInformation j - translationError j)) =
        (∑ j ∈ Finset.range n, mutualInformation j) -
          ∑ j ∈ Finset.range n, translationError j := by
    rw [Finset.sum_sub_distrib]
  rw [hsum] at htel
  linarith

/-- Conditional finite form of Tao's entropy-decrement selection. Given the
paper's per-scale entropy-rate inequality and a bound on total translation
error, some stage has small mutual information. The arithmetic estimate is
not assumed or claimed to be proved by this lemma. -/
theorem exists_scale_with_small_mutual_information
    {n : ℕ} (hn : 0 < n)
    (initialBudget errorBudget : ℝ)
    (entropyRate mutualInformation translationError : ℕ → ℝ)
    (step_estimate : ∀ j,
      entropyRate (j + 1) ≤ entropyRate j - mutualInformation j +
        translationError j)
    (entropyRate_nonneg : 0 ≤ entropyRate n)
    (entropyRate_initial_le : entropyRate 0 ≤ initialBudget)
    (translationError_sum_le :
      (∑ j ∈ Finset.range n, translationError j) ≤ errorBudget)
    (threshold : ℕ → ℝ)
    (total_budget_lt_threshold :
      initialBudget + errorBudget <
        ∑ j ∈ Finset.range n, threshold j) :
    ∃ j ∈ Finset.range n, mutualInformation j ≤ threshold j := by
  have hinformation_sum := mutualInformation_sum_le_entropy_rate_drop n
    entropyRate mutualInformation translationError step_estimate
  have htotal :
      (∑ j ∈ Finset.range n, mutualInformation j) ≤
        initialBudget + errorBudget := by
    linarith
  by_contra hnone
  have hlarge : ∀ j ∈ Finset.range n,
      threshold j < mutualInformation j := by
    intro j hj
    by_contra hnot
    exact hnone ⟨j, hj, not_lt.mp hnot⟩
  have hsum :
      (∑ j ∈ Finset.range n, threshold j) <
        ∑ j ∈ Finset.range n, mutualInformation j := by
    refine Finset.sum_lt_sum (fun j hj => le_of_lt (hlarge j hj)) ?_
    exact ⟨0, Finset.mem_range.mpr hn,
      hlarge 0 (Finset.mem_range.mpr hn)⟩
  linarith

/-- Mutual information is stable under a fitting growing shift for each fixed
finite block, provided the shift is `o` of the logarithmic-window mass. This
does not give a modulus uniform in the block size. -/
theorem tendsto_taoLiouvillePairShiftedJointMutualInformation_difference_of_growing_shift
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H : ℕ) (shift : ℝ → ℕ)
    (hfit : ∀ᶠ x in atTop,
      Nat.floor (x / omega x) < Nat.floor x ∧
        Nat.floor (x / omega x) + shift x ≤ Nat.floor x)
    (hshift_rate : Tendsto (fun x =>
      (shift x : ℝ) /
        (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega, 1 / (n : ℝ))) atTop (nhds 0)) :
    Tendsto (fun x =>
      |mutualInformation (taoLiouvillePairShiftedJointDistribution
          x omega a epsilon H (shift x)) -
        mutualInformation (taoLiouvillePairJointDistribution
          x omega a epsilon H)|) atTop (nhds 0) := by
  let stateType :=
    (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)
  let shifted : ℝ → stateType → ℝ := fun x =>
    taoLiouvillePairShiftedJointDistribution x omega a epsilon H (shift x)
  let unshifted : ℝ → stateType → ℝ := fun x =>
    taoLiouvillePairJointDistribution x omega a epsilon H
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have hshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      shifted x state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H (shift x) hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H (shift x) hx) state
  have hunshiftedProbability : ∀ᶠ x in atTop, ∀ state : stateType,
      unshifted x state ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro state
    exact probabilityMass_mem_Icc_of_sum_eq_one (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) state
  have hshiftedFirst : ∀ᶠ x in atTop, ∀ block : Fin H → Bool × Bool,
      firstMarginal (shifted x) block ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro block
    exact firstMarginal_mem_Icc_of_joint_probability (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H (shift x) hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H (shift x) hx) block
  have hunshiftedFirst : ∀ᶠ x in atTop, ∀ block : Fin H → Bool × Bool,
      firstMarginal (unshifted x) block ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro block
    exact firstMarginal_mem_Icc_of_joint_probability (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) block
  have hshiftedSecond : ∀ᶠ x in atTop,
      ∀ residue : Fin (taoMediumPrimeModulus epsilon H),
        secondMarginal (shifted x) residue ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro residue
    exact secondMarginal_mem_Icc_of_joint_probability (shifted x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H (shift x) hx state)
      (taoLiouvillePairShiftedJointDistribution_sum_eq_one
        x omega a epsilon H (shift x) hx) residue
  have hunshiftedSecond : ∀ᶠ x in atTop,
      ∀ residue : Fin (taoMediumPrimeModulus epsilon H),
        secondMarginal (unshifted x) residue ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hwindow] with x hx
    intro residue
    exact secondMarginal_mem_Icc_of_joint_probability (unshifted x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
      (taoLiouvillePairJointDistribution_sum_eq_one
        x omega a epsilon H hx) residue
  exact tendsto_mutualInformation_difference_of_l1
    shifted unshifted hshiftedProbability hunshiftedProbability
    hshiftedFirst hunshiftedFirst hshiftedSecond hunshiftedSecond
    (tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_growing_shift
      omega homega_atTop homega_lower homega_upper a epsilon H shift hfit hshift_rate)

/-- Finite conditional block splitting: the entropy of the concatenated pair
is at most the entropy of the conditioning variable plus the two conditional
block entropies. This is the exact algebraic core of Tao's conditioned
approximate subadditivity step, before translating one block law. -/
theorem shannonEntropy_secondMarginal_pair_le_conditioning_add
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : γ × (α × β) → ℝ)
    (hp_nonneg : ∀ cab, 0 ≤ p cab)
    (hp_sum : ∑ cab, p cab = 1) :
    shannonEntropy (secondMarginal p) ≤
      shannonEntropy (firstMarginal p) +
        conditionalEntropySecond
          (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b))) +
        conditionalEntropySecond
          (fun cb : γ × β => ∑ a, p (cb.1, (a, cb.2))) := by
  let pswap : (α × β) × γ → ℝ := fun xc => p (xc.2, xc.1)
  have hswap_nonneg (xc : (α × β) × γ) : 0 ≤ pswap xc :=
    hp_nonneg (xc.2, xc.1)
  have hfirst_swap : firstMarginal pswap = secondMarginal p := by
    funext ab
    simp [pswap, firstMarginal, secondMarginal]
  have hentropy_swap : shannonEntropy pswap = shannonEntropy p := by
    exact shannonEntropy_recode p (Equiv.prodComm γ (α × β))
  have hchain_swap := shannonEntropy_joint_eq_first_add_conditional
    pswap hswap_nonneg
  rw [hfirst_swap, hentropy_swap] at hchain_swap
  have hcond_swap_nonneg := conditionalEntropySecond_nonneg pswap hswap_nonneg
  have hbound : shannonEntropy (secondMarginal p) ≤ shannonEntropy p := by
    linarith [hchain_swap]
  have hchain := shannonEntropy_joint_eq_first_add_conditional p hp_nonneg
  have hsub := conditionalEntropy_pair_le_sum p hp_nonneg hp_sum
  linarith

/-- Finite entropy-decrement inequality for one block split. The information
term is the mutual information of the prefix with the conditioning variable;
the remaining tail conditional entropy is explicit and must be compared with
the prefix conditional entropy by a separate translation argument. -/
theorem shannonEntropy_pair_le_information_decrement
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : γ × (α × β) → ℝ)
    (hp_nonneg : ∀ cab, 0 ≤ p cab)
    (hp_sum : ∑ cab, p cab = 1) :
    shannonEntropy (secondMarginal p) ≤
      shannonEntropy (firstMarginal p) +
        shannonEntropy (secondMarginal
          (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b)))) -
        mutualInformation (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b))) +
        conditionalEntropySecond
          (fun cb : γ × β => ∑ a, p (cb.1, (a, cb.2))) := by
  let pA : γ × α → ℝ := fun ca => ∑ b, p (ca.1, (ca.2, b))
  have hpA_nonneg (ca : γ × α) : 0 ≤ pA ca := by
    dsimp [pA]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hsplit := shannonEntropy_secondMarginal_pair_le_conditioning_add
    p hp_nonneg hp_sum
  have hinfo : mutualInformation pA =
      shannonEntropy (secondMarginal pA) - conditionalEntropySecond pA := by
    unfold mutualInformation
    rw [shannonEntropy_joint_eq_first_add_conditional pA hpA_nonneg]
    ring
  linarith

/-- Rewrite the finite information decrement as a two-copy conditional
entropy bound plus the absolute mismatch between the tail and prefix
conditionals. This form keeps the translation error explicit. -/
theorem shannonEntropy_pair_le_conditionals_with_translation_error
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : γ × (α × β) → ℝ)
    (hp_nonneg : ∀ cab, 0 ≤ p cab)
    (hp_sum : ∑ cab, p cab = 1) :
    shannonEntropy (secondMarginal p) ≤
      shannonEntropy (firstMarginal p) +
        2 * shannonEntropy (secondMarginal
          (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b)))) +
        |conditionalEntropySecond
            (fun cb : γ × β => ∑ a, p (cb.1, (a, cb.2))) -
          conditionalEntropySecond
            (fun ca : γ × α => ∑ b, p (ca.1, (ca.2, b)))| := by
  let prefixLaw : γ × α → ℝ := fun ca => ∑ b, p (ca.1, (ca.2, b))
  let tailLaw : γ × β → ℝ := fun cb => ∑ a, p (cb.1, (a, cb.2))
  have hprefix_nonneg (ca : γ × α) : 0 ≤ prefixLaw ca := by
    dsimp [prefixLaw]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hdecrement := shannonEntropy_pair_le_information_decrement
    p hp_nonneg hp_sum
  change shannonEntropy (secondMarginal p) ≤
    shannonEntropy (firstMarginal p) +
      shannonEntropy (secondMarginal prefixLaw) -
        mutualInformation prefixLaw + conditionalEntropySecond tailLaw at hdecrement
  have hinformation : mutualInformation prefixLaw =
      shannonEntropy (secondMarginal prefixLaw) -
        conditionalEntropySecond prefixLaw :=
    mutualInformation_eq_entropy_sub_conditional prefixLaw hprefix_nonneg
  have herr := le_abs_self
    (conditionalEntropySecond tailLaw - conditionalEntropySecond prefixLaw)
  have hprefix_total : ∑ ca, prefixLaw ca = 1 := by
    calc
      ∑ ca, prefixLaw ca =
          ∑ cab : (γ × α) × β, p (cab.1.1, (cab.1.2, cab.2)) := by
        simp [prefixLaw, Fintype.sum_prod_type]
      _ = ∑ cab : γ × (α × β), p cab :=
        Equiv.sum_comp (Equiv.prodAssoc γ α β) p
      _ = 1 := hp_sum
  have hsecond_total : ∑ a, secondMarginal prefixLaw a = 1 := by
    calc
      ∑ a, secondMarginal prefixLaw a = ∑ ca, prefixLaw ca := by
        unfold secondMarginal
        rw [Finset.sum_comm]
        rw [← Fintype.sum_prod_type]
      _ = 1 := hprefix_total
  have hsecond_nonneg (a : α) : 0 ≤ secondMarginal prefixLaw a := by
    unfold secondMarginal
    exact Finset.sum_nonneg fun c _ => hprefix_nonneg (c, a)
  have hprefix_entropy_nonneg := shannonEntropy_nonneg_of_probability
    (secondMarginal prefixLaw) hsecond_nonneg hsecond_total
  have hprefix_mi_nonneg := mutualInformation_nonneg
    prefixLaw hprefix_nonneg hprefix_total
  change shannonEntropy (secondMarginal p) ≤
    shannonEntropy (firstMarginal p) +
      2 * shannonEntropy (secondMarginal prefixLaw) +
        |conditionalEntropySecond tailLaw -
          conditionalEntropySecond prefixLaw|
  rw [hinformation] at hdecrement
  linarith [hprefix_mi_nonneg, hprefix_entropy_nonneg]

/-- The finite information decrement instantiated on the actual
logarithmically weighted Tao sign-pair split law. The conditioning variable is
the medium-prime residue, the first block is the prefix, and the second block
is sampled at the aligned shift. The remaining tail conditional entropy stays
explicit; this theorem does not assert that it is close to the prefix term. -/
theorem taoLiouvillePairSplit_entropy_decrement
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
    shannonEntropy (secondMarginal p) ≤
      shannonEntropy (firstMarginal p) +
        shannonEntropy (secondMarginal
          (fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b)))) -
        mutualInformation
          (fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))) +
        conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              p (cb.1, (b, cb.2))) := by
  classical
  dsimp
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let observation := fun n : ℕ =>
    (taoMediumPrimeResidue epsilon H n,
      (taoLiouvillePairBlock a H n, taoLiouvillePairBlock a H (n + q)))
  have hweight_nonneg : ∀ n ∈ samples, 0 ≤ weight n := by
    intro n hn
    dsimp [weight, taoLogWindowWeight, samples,
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow]
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact div_nonneg (by positivity) (taoLogWindowMass_pos x omega hwindow).le
  have hp_nonneg : ∀ state,
      0 ≤ weightedDistribution samples observation weight state :=
    weightedDistribution_nonneg samples observation weight hweight_nonneg
  have hp_sum :
      ∑ state, weightedDistribution samples observation weight state = 1 := by
    rw [weightedDistribution_sum_eq_sum_weights]
    exact taoLogWindowWeight_sum_eq_one x omega hwindow
  exact shannonEntropy_pair_le_information_decrement
    (taoLiouvillePairSplitJointDistribution x omega a epsilon H q)
    (by simpa [taoLiouvillePairSplitJointDistribution, samples, observation, weight]
      using hp_nonneg)
    (by simpa [taoLiouvillePairSplitJointDistribution, samples, observation, weight]
      using hp_sum)

/-- Aligned concatenation form of the preceding information decrement. When
`H = a*q`, the prefix and the sample beginning at `n+q` concatenate to the
length-`2H` block of the common-dilation Liouville pair. The right side keeps
the conditional tail entropy explicit, so the estimate does not hide the
translation comparison required by Tao's asymptotic argument. -/
theorem taoLiouvillePairAlignedSplit_entropy_decrement
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hH : H = a.val * q)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a (H + H)) (taoLogWindowWeight x omega)) ≤
      let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
      shannonEntropy (firstMarginal p) +
        shannonEntropy (secondMarginal
          (fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b)))) -
        mutualInformation
          (fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))) +
        conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool, p (cb.1, (b, cb.2))) := by
  classical
  dsimp
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let splitObs := fun n : ℕ =>
    (taoLiouvillePairBlock a H n, taoLiouvillePairBlock a H (n + q))
  let splitLaw := weightedDistribution samples splitObs weight
  let fullLaw := weightedDistribution samples
    (taoLiouvillePairBlock a (H + H)) weight
  let e := pairBlockSplitEquiv H H
  have hobs :
      (fun n => e (taoLiouvillePairBlock a (H + H) n)) = splitObs := by
    funext n
    exact taoLiouvillePairBlock_split a H H n q hH
  have hsplit : splitLaw = fun state => fullLaw (e.symm state) := by
    change weightedDistribution samples splitObs weight =
      fun state => weightedDistribution samples
        (taoLiouvillePairBlock a (H + H)) weight
          ((pairBlockSplitEquiv H H).symm state)
    rw [← hobs]
    exact weightedDistribution_map_equiv samples
      (taoLiouvillePairBlock a (H + H)) weight (pairBlockSplitEquiv H H)
  have hentropy_split : shannonEntropy splitLaw = shannonEntropy fullLaw := by
    rw [hsplit]
    exact shannonEntropy_recode fullLaw (pairBlockSplitEquiv H H)
  let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
  have hsecond : secondMarginal p = splitLaw := by
    change secondMarginal (weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n,
        (taoLiouvillePairBlock a H n, taoLiouvillePairBlock a H (n + q))))
      weight) = weightedDistribution samples splitObs weight
    exact weightedDistribution_secondMarginal samples
      (fun n => taoMediumPrimeResidue epsilon H n) splitObs weight
  have hfull : shannonEntropy (secondMarginal p) = shannonEntropy fullLaw := by
    rw [hsecond, hentropy_split]
  have hdecrement := taoLiouvillePairSplit_entropy_decrement
    x omega a epsilon H q hwindow
  rw [← hfull]
  exact hdecrement

/-- **Fixed-conditioning relative subadditivity for arbitrary block lengths.**
The length-`H₁ + H₂` observation is the concatenation of the prefix and the
translated tail whenever `H₁ = a*q`. Its entropy is bounded by the entropy of
the one fixed medium-prime residue together with the conditional entropies of
both pieces given that residue. In particular, increasing `H₁` does not
replace the conditioning residue by a larger-scale residue. -/
theorem taoLiouvillePairGeneralSplit_conditioned_subadd
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ)
    (H H₁ H₂ q : ℕ) (hH₁ : H₁ = a.val * q)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let p := taoLiouvillePairGeneralSplitJointDistribution
      x omega a epsilon H H₁ H₂ q
    shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a (H₁ + H₂)) (taoLogWindowWeight x omega)) ≤
      shannonEntropy (firstMarginal p) +
        conditionalEntropySecond
          (fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H₁ → Bool × Bool) =>
            ∑ b : Fin H₂ → Bool × Bool, p (ca.1, (ca.2, b))) +
        conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H₂ → Bool × Bool) =>
            ∑ a' : Fin H₁ → Bool × Bool, p (cb.1, (a', cb.2))) := by
  classical
  dsimp
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let splitObs := fun n : ℕ =>
    (taoLiouvillePairBlock a H₁ n, taoLiouvillePairBlock a H₂ (n + q))
  let p := taoLiouvillePairGeneralSplitJointDistribution
    x omega a epsilon H H₁ H₂ q
  let splitLaw := weightedDistribution samples splitObs weight
  let fullLaw := weightedDistribution samples
    (taoLiouvillePairBlock a (H₁ + H₂)) weight
  have hweight_nonneg : ∀ n ∈ samples, 0 ≤ weight n := by
    intro n hn
    dsimp [weight, taoLogWindowWeight, samples,
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow]
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact div_nonneg (by positivity) (taoLogWindowMass_pos x omega hwindow).le
  have hp_nonneg : ∀ state, 0 ≤ p state := by
    intro state
    change 0 ≤ weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n,
        (taoLiouvillePairBlock a H₁ n, taoLiouvillePairBlock a H₂ (n + q))))
      weight state
    exact weightedDistribution_nonneg samples _ weight hweight_nonneg state
  have hp_sum : ∑ state, p state = 1 := by
    change (∑ state, weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n,
        (taoLiouvillePairBlock a H₁ n, taoLiouvillePairBlock a H₂ (n + q))))
      weight state) = 1
    rw [weightedDistribution_sum_eq_sum_weights]
    exact taoLogWindowWeight_sum_eq_one x omega hwindow
  have hobs :
      (fun n => pairBlockSplitEquiv H₁ H₂
        (taoLiouvillePairBlock a (H₁ + H₂) n)) = splitObs := by
    funext n
    exact taoLiouvillePairBlock_split a H₁ H₂ n q hH₁
  have hsplit : splitLaw = fun state => fullLaw
      ((pairBlockSplitEquiv H₁ H₂).symm state) := by
    change weightedDistribution samples splitObs weight =
      fun state => weightedDistribution samples
        (taoLiouvillePairBlock a (H₁ + H₂)) weight
          ((pairBlockSplitEquiv H₁ H₂).symm state)
    rw [← hobs]
    exact weightedDistribution_map_equiv samples
      (taoLiouvillePairBlock a (H₁ + H₂)) weight
      (pairBlockSplitEquiv H₁ H₂)
  have hentropy : shannonEntropy splitLaw = shannonEntropy fullLaw := by
    rw [hsplit]
    exact shannonEntropy_recode fullLaw (pairBlockSplitEquiv H₁ H₂)
  have hsecond : secondMarginal p = splitLaw := by
    change secondMarginal (weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n, splitObs n)) weight) =
        weightedDistribution samples splitObs weight
    exact weightedDistribution_secondMarginal samples
      (taoMediumPrimeResidue epsilon H) splitObs weight
  have hsub := shannonEntropy_secondMarginal_pair_le_conditioning_add
    p hp_nonneg hp_sum
  have hfull : shannonEntropy (secondMarginal p) = shannonEntropy fullLaw := by
    rw [hsecond, hentropy]
  calc
    _ = shannonEntropy (secondMarginal p) := hfull.symm
    _ ≤ _ := hsub

/-- **Finite information decrement at a fixed residue scale.** Rewriting the
prefix conditional entropy as `H(prefix) - I(prefix; residue)` exposes the
mutual-information decrement while preserving the original conditioning
residue for both pieces. This is the exact finite inequality that is iterated
in Tao's entropy-decrement argument; replacing the tail term by the prefix
term still requires the separate translated-law limit. -/
theorem taoLiouvillePairGeneralSplit_information_decrement
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ)
    (H H₁ H₂ q : ℕ) (hH₁ : H₁ = a.val * q)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let p := taoLiouvillePairGeneralSplitJointDistribution
      x omega a epsilon H H₁ H₂ q
    let prefixLaw := fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H₁ → Bool × Bool) =>
      ∑ b : Fin H₂ → Bool × Bool, p (ca.1, (ca.2, b))
    let tailLaw := fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H₂ → Bool × Bool) =>
      ∑ a' : Fin H₁ → Bool × Bool, p (cb.1, (a', cb.2))
    shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a (H₁ + H₂)) (taoLogWindowWeight x omega)) ≤
      shannonEntropy (firstMarginal p) +
        shannonEntropy (secondMarginal prefixLaw) -
          mutualInformation prefixLaw +
        conditionalEntropySecond tailLaw := by
  classical
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let p := taoLiouvillePairGeneralSplitJointDistribution
    x omega a epsilon H H₁ H₂ q
  let prefixLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H₁ → Bool × Bool) → ℝ :=
    fun ca => ∑ b : Fin H₂ → Bool × Bool, p (ca.1, (ca.2, b))
  let tailLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H₂ → Bool × Bool) → ℝ :=
    fun cb => ∑ a' : Fin H₁ → Bool × Bool, p (cb.1, (a', cb.2))
  have hweight_nonneg : ∀ n ∈ samples, 0 ≤ weight n := by
    intro n hn
    dsimp [weight, taoLogWindowWeight, samples,
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow]
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact div_nonneg (by positivity) (taoLogWindowMass_pos x omega hwindow).le
  have hp_nonneg : ∀ state, 0 ≤ p state := by
    intro state
    dsimp [p, taoLiouvillePairGeneralSplitJointDistribution]
    exact weightedDistribution_nonneg samples _ weight hweight_nonneg state
  have hp_sum : ∑ state, p state = 1 := by
    change (∑ state, weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n,
        (taoLiouvillePairBlock a H₁ n, taoLiouvillePairBlock a H₂ (n + q))))
      weight state) = 1
    rw [weightedDistribution_sum_eq_sum_weights]
    exact taoLogWindowWeight_sum_eq_one x omega hwindow
  have hprefix_nonneg (ca : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H₁ → Bool × Bool)) : 0 ≤ prefixLaw ca := by
    dsimp [prefixLaw]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hprefix_total : ∑ ca, prefixLaw ca = 1 := by
    calc
      ∑ ca, prefixLaw ca =
          ∑ cab : (Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H₁ → Bool × Bool)) × (Fin H₂ → Bool × Bool),
            p (cab.1.1, (cab.1.2, cab.2)) := by
        simp [prefixLaw, Fintype.sum_prod_type]
      _ = ∑ cab : Fin (taoMediumPrimeModulus epsilon H) ×
            ((Fin H₁ → Bool × Bool) × (Fin H₂ → Bool × Bool)), p cab :=
          Equiv.sum_comp
            (Equiv.prodAssoc (Fin (taoMediumPrimeModulus epsilon H))
              (Fin H₁ → Bool × Bool) (Fin H₂ → Bool × Bool)) p
      _ = 1 := hp_sum
  have hprefix_mi_nonneg := mutualInformation_nonneg
    prefixLaw hprefix_nonneg hprefix_total
  have hbound := taoLiouvillePairGeneralSplit_conditioned_subadd
    x omega a epsilon H H₁ H₂ q hH₁ hwindow
  change shannonEntropy (weightedDistribution samples
      (taoLiouvillePairBlock a (H₁ + H₂)) weight) ≤
    shannonEntropy (firstMarginal p) +
      conditionalEntropySecond prefixLaw +
      conditionalEntropySecond tailLaw at hbound
  have hinfo := mutualInformation_eq_entropy_sub_conditional
    prefixLaw hprefix_nonneg
  have hconditional : conditionalEntropySecond prefixLaw =
      shannonEntropy (secondMarginal prefixLaw) -
        mutualInformation prefixLaw := by
    linarith
  rw [hconditional] at hbound
  linarith [hprefix_mi_nonneg]

/-- **Normalized dyadic entropy decrement.** For an aligned prefix of length
`H = a*q`, the entropy rate at length `2H` is bounded by the rate at `H`
minus the prefix/residue mutual information per coordinate, plus the sharp
`ε²` residue-entropy cost and the explicit conditional-translation error.
This is the finite-scale step needed by the telescoping selector. -/
theorem taoLiouvillePairDyadicEntropyRate_decrement
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hH : H = a.val * q) (hHpos : 0 < H)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
    let prefixLaw := fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool) =>
      ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))
    let tailLaw := fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool) =>
      ∑ b : Fin H → Bool × Bool, p (cb.1, (b, cb.2))
    shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon (2 * H)) / (2 * H : ℝ) ≤
      shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon H) / (H : ℝ) -
      mutualInformation prefixLaw / (H : ℝ) +
      ((Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4) /
        (2 * H : ℝ) +
      |conditionalEntropySecond tailLaw -
        conditionalEntropySecond prefixLaw| / (2 * H : ℝ) := by
  classical
  dsimp
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let residue := fun n : ℕ => taoMediumPrimeResidue epsilon H n
  let block := fun n : ℕ => taoLiouvillePairBlock a H n
  let tail := fun n : ℕ => taoLiouvillePairBlock a H (n + q)
  let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
  let prefixLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) → ℝ :=
    fun ca => ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))
  let tailLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) → ℝ :=
    fun cb => ∑ b : Fin H → Bool × Bool, p (cb.1, (b, cb.2))
  let jointLaw := taoLiouvillePairJointDistribution x omega a epsilon H
  have hweight_nonneg : ∀ n ∈ samples, 0 ≤ weight n := by
    intro n hn
    dsimp [weight, taoLogWindowWeight, samples,
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow]
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact div_nonneg (by positivity) (taoLogWindowMass_pos x omega hwindow).le
  have hp_nonneg : ∀ state, 0 ≤ p state := by
    intro state
    change 0 ≤ weightedDistribution samples
      (fun n => (residue n, (block n, tail n))) weight state
    exact weightedDistribution_nonneg samples _ weight hweight_nonneg state
  have hp_sum : ∑ state, p state = 1 := by
    change (∑ state, weightedDistribution samples
      (fun n => (residue n, (block n, tail n))) weight state) = 1
    rw [weightedDistribution_sum_eq_sum_weights]
    exact taoLogWindowWeight_sum_eq_one x omega hwindow
  have hfirst_residue : firstMarginal p =
      weightedDistribution samples residue weight := by
    change firstMarginal (weightedDistribution samples
      (fun n => (residue n, (block n, tail n))) weight) = _
    exact weightedDistribution_firstMarginal samples residue
      (fun n => (block n, tail n)) weight
  have hsecond_residue : secondMarginal jointLaw =
      weightedDistribution samples residue weight := by
    change secondMarginal (weightedDistribution samples
      (fun n => (block n, residue n)) weight) = _
    exact weightedDistribution_secondMarginal samples block residue weight
  have hresidue_entropy : shannonEntropy (firstMarginal p) ≤
      (Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 := by
    rw [hfirst_residue, ← hsecond_residue]
    exact taoLiouvillePairResidueEntropy_le_scaled
      x omega a epsilon H hwindow
  have hprefix_law : prefixLaw =
      weightedDistribution samples (fun n => (residue n, block n)) weight := by
    funext ca
    change (∑ b : Fin H → Bool × Bool,
        weightedDistribution samples
          (fun n => (residue n, (block n, tail n))) weight
          (ca.1, (ca.2, b))) =
      weightedDistribution samples (fun n => (residue n, block n)) weight ca
    exact congrFun (weightedDistribution_contract_last
      samples residue block tail weight) ca
  have hprefix_block : secondMarginal prefixLaw =
      taoLiouvillePairBlockDistribution x omega a epsilon H := by
    rw [hprefix_law, taoLiouvillePairBlockDistribution_eq_weighted]
    exact weightedDistribution_secondMarginal samples residue block weight
  have hprefix_nonneg (ca : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool)) : 0 ≤ prefixLaw ca := by
    dsimp [prefixLaw]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hprefix_total : ∑ ca, prefixLaw ca = 1 := by
    calc
      ∑ ca, prefixLaw ca =
          ∑ cab : (Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool)) × (Fin H → Bool × Bool),
            p (cab.1.1, (cab.1.2, cab.2)) := by
        simp [prefixLaw, Fintype.sum_prod_type]
      _ = ∑ cab : Fin (taoMediumPrimeModulus epsilon H) ×
            ((Fin H → Bool × Bool) × (Fin H → Bool × Bool)), p cab :=
          Equiv.sum_comp
            (Equiv.prodAssoc (Fin (taoMediumPrimeModulus epsilon H))
              (Fin H → Bool × Bool) (Fin H → Bool × Bool)) p
      _ = 1 := hp_sum
  have hprefix_mi_nonneg := mutualInformation_nonneg
    prefixLaw hprefix_nonneg hprefix_total
  have hinfo := mutualInformation_eq_entropy_sub_conditional
    prefixLaw hprefix_nonneg
  have hconditional : conditionalEntropySecond prefixLaw =
      shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon H) - mutualInformation prefixLaw := by
    rw [← hprefix_block]
    linarith
  have hdecrement := taoLiouvillePairGeneralSplit_information_decrement
    x omega a epsilon H H H q hH hwindow
  change shannonEntropy (weightedDistribution samples
      (taoLiouvillePairBlock a (H + H)) weight) ≤
    shannonEntropy (firstMarginal p) +
      shannonEntropy (secondMarginal prefixLaw) - mutualInformation prefixLaw +
      conditionalEntropySecond tailLaw at hdecrement
  rw [hprefix_block, hinfo] at hdecrement
  have herr := le_abs_self
    (conditionalEntropySecond tailLaw - conditionalEntropySecond prefixLaw)
  have hfinite : shannonEntropy (weightedDistribution samples
      (taoLiouvillePairBlock a (H + H)) weight) ≤
      (Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 +
        2 * shannonEntropy
          (taoLiouvillePairBlockDistribution x omega a epsilon H) -
        2 * mutualInformation prefixLaw +
        |conditionalEntropySecond tailLaw - conditionalEntropySecond prefixLaw| := by
    linarith [hresidue_entropy, hprefix_mi_nonneg]
  have hscaled :
      shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon (2 * H)) / (2 * H : ℝ) ≤
        ((Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 +
          2 * shannonEntropy
            (taoLiouvillePairBlockDistribution x omega a epsilon H) -
          2 * mutualInformation prefixLaw +
          |conditionalEntropySecond tailLaw -
            conditionalEntropySecond prefixLaw|) / (2 * H : ℝ) := by
    have hden : 0 < (2 * H : ℝ) := by exact_mod_cast (Nat.mul_pos (by decide) hHpos)
    have hlength : H + H = 2 * H := by omega
    have hfinite' := hfinite
    rw [hlength] at hfinite'
    have h := div_le_div_of_nonneg_right hfinite' hden.le
    simpa [taoLiouvillePairBlockDistribution_eq_weighted] using h
  have hHreal : (H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hHpos)
  have hrewrite :
      ((Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4 +
          2 * shannonEntropy
            (taoLiouvillePairBlockDistribution x omega a epsilon H) -
          2 * mutualInformation prefixLaw +
          |conditionalEntropySecond tailLaw -
            conditionalEntropySecond prefixLaw|) / (2 * H : ℝ) =
        shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) / (H : ℝ) -
        mutualInformation prefixLaw / (H : ℝ) +
        ((Nat.floor (epsilon ^ 2 * (H : ℝ)) : ℝ) * Real.log 4) /
          (2 * H : ℝ) +
        |conditionalEntropySecond tailLaw -
          conditionalEntropySecond prefixLaw| / (2 * H : ℝ) := by
    field_simp [hHreal]
    <;> ring
  rw [hrewrite] at hscaled
  exact hscaled

/-- Translation error in the actual finite Tao split: the tail conditional
entropy minus the prefix conditional entropy, both conditioned on the
medium-prime residue at the original sample. -/
def taoLiouvillePairSplitConditionalEntropyError
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ) : ℝ :=
  conditionalEntropySecond
      (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool,
          taoLiouvillePairSplitJointDistribution
            x omega a epsilon H q (rb.1, (b, rb.2))) -
    conditionalEntropySecond
      (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool,
          taoLiouvillePairSplitJointDistribution
            x omega a epsilon H q (rb.1, (rb.2, b)))

/-- The entropy decrement estimate along the aligned dyadic scale
`H_k = a * 2^k`.  This is the finite-scale form needed to feed the actual
Tao block laws into the telescoping lemma above.  The residue and translation
costs are kept explicit so no limiting or uniformity claim is hidden here. -/
theorem taoLiouvillePairAlignedDyadicStep
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (k : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let H : ℕ := a.val * 2 ^ k
    let q : ℕ := 2 ^ k
    let prefixLaw : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool) → ℝ :=
      fun ca => ∑ b : Fin H → Bool × Bool,
        taoLiouvillePairSplitJointDistribution
          x omega a epsilon H q (ca.1, (ca.2, b))
    shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon (a.val * 2 ^ (k + 1))) /
        (a.val * 2 ^ (k + 1) : ℝ) ≤
      shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon (a.val * 2 ^ k)) /
        (a.val * 2 ^ k : ℝ) -
      mutualInformation prefixLaw / (a.val * 2 ^ k : ℝ) +
      ((Nat.floor (epsilon ^ 2 * (a.val * 2 ^ k : ℝ)) : ℝ) * Real.log 4) /
        (2 * (a.val * 2 ^ k : ℝ)) +
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (a.val * 2 ^ k) (2 ^ k)| /
        (2 * (a.val * 2 ^ k : ℝ) : ℝ) := by
  classical
  dsimp
  let H := a.val * 2 ^ k
  let q := 2 ^ k
  let prefixLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) → ℝ :=
    fun ca => ∑ b : Fin H → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon H q (ca.1, (ca.2, b))
  have hHpos : 0 < H := Nat.mul_pos a.pos (by positivity)
  have hstep := taoLiouvillePairDyadicEntropyRate_decrement
    x omega a epsilon H q rfl hHpos hwindow
  have hindex : a.val * 2 ^ (k + 1) = 2 * (a.val * 2 ^ k) := by
    rw [pow_succ]
    ring
  have hindex_mul : a.val * (2 ^ k * 2) = 2 * (a.val * 2 ^ k) := by
    ring
  have hEntropyIndex := congrArg
    (fun m : ℕ => shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon m)) hindex_mul
  have hScaledEntropy := congrArg
    (fun z : ℝ => z * (2 : ℝ) ^ k * 2) hEntropyIndex
  convert hstep using 1 <;>
    simp [H, q, prefixLaw, taoLiouvillePairSplitConditionalEntropyError,
      hindex, hindex_mul, hEntropyIndex, Nat.pow_succ, Nat.cast_mul,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, two_mul] <;>
      field_simp
  · calc
      _ = shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon (a.val * (2 ^ k * 2))) * (2 : ℝ) ^ k * 2 := by
            rw [show (1 : ℝ) + 1 = 2 by norm_num]
            rfl
      _ = shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon (2 * (a.val * 2 ^ k))) * (2 : ℝ) ^ k * 2 := hScaledEntropy
      _ = _ := by rw [pow_succ]; ring

/-- Finite dyadic entropy decrement for Tao's actual logarithmic-window law.
The sum of normalized mutual informations is bounded by the initial entropy
rate, the accumulated medium-prime residue costs, and the accumulated
conditional-translation errors.  The endpoint entropy is retained explicitly;
its nonnegativity can be supplied separately when selecting a good scale. -/
theorem taoLiouvillePairAlignedDyadicMutualInformation_sum_bound
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (n : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let H : ℕ → ℕ := fun k => a.val * 2 ^ k
    let q : ℕ → ℕ := fun k => 2 ^ k
    let prefixLaw : ∀ k,
        Fin (taoMediumPrimeModulus epsilon (H k)) ×
          (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
      ∑ b : Fin (H k) → Bool × Bool,
        taoLiouvillePairSplitJointDistribution
          x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
    let entropyRate : ℕ → ℝ := fun k =>
      shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon (H k)) / (H k : ℝ)
    let information : ℕ → ℝ := fun k =>
      mutualInformation (prefixLaw k) / (H k : ℝ)
    let accumulatedCost : ℕ → ℝ := fun k =>
      ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
          (2 * (H k : ℝ)) +
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
    (∑ k ∈ Finset.range n, information k) ≤
      entropyRate 0 - entropyRate n +
        ∑ k ∈ Finset.range n, accumulatedCost k := by
  classical
  dsimp
  let H : ℕ → ℕ := fun k => a.val * 2 ^ k
  let q : ℕ → ℕ := fun k => 2 ^ k
  let prefixLaw : ∀ k,
      Fin (taoMediumPrimeModulus epsilon (H k)) ×
        (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
    ∑ b : Fin (H k) → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
  let entropyRate : ℕ → ℝ := fun k =>
    shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon (H k)) / (H k : ℝ)
  let information : ℕ → ℝ := fun k =>
    mutualInformation (prefixLaw k) / (H k : ℝ)
  let accumulatedCost : ℕ → ℝ := fun k =>
    ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
        (2 * (H k : ℝ)) +
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
  have hstep : ∀ k, entropyRate (k + 1) ≤
      entropyRate k - information k + accumulatedCost k := by
    intro k
    have h := taoLiouvillePairAlignedDyadicStep x omega a epsilon k hwindow
    convert h using 1 <;>
      simp [H, q, prefixLaw, entropyRate, information, accumulatedCost,
        Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
        two_mul] <;> ring_nf
  have hsum := mutualInformation_sum_le_entropy_rate_drop
    n entropyRate information accumulatedCost hstep
  simpa [H, q, prefixLaw, information, entropyRate, accumulatedCost] using hsum

/-- The finite dyadic information budget has the uniform sign-alphabet bound
at its initial endpoint; the terminal entropy-rate is discharged by
nonnegativity of Shannon entropy. -/
theorem taoLiouvillePairAlignedDyadicMutualInformation_le_budget
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (n : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let H : ℕ → ℕ := fun k => a.val * 2 ^ k
    let q : ℕ → ℕ := fun k => 2 ^ k
    let prefixLaw : ∀ k,
        Fin (taoMediumPrimeModulus epsilon (H k)) ×
          (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
      ∑ b : Fin (H k) → Bool × Bool,
        taoLiouvillePairSplitJointDistribution
          x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
    let information : ℕ → ℝ := fun k =>
      mutualInformation (prefixLaw k) / (H k : ℝ)
    let accumulatedCost : ℕ → ℝ := fun k =>
      ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
          (2 * (H k : ℝ)) +
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
    (∑ k ∈ Finset.range n, information k) ≤
      2 * Real.log 2 + ∑ k ∈ Finset.range n, accumulatedCost k := by
  classical
  dsimp
  let H : ℕ → ℕ := fun k => a.val * 2 ^ k
  let q : ℕ → ℕ := fun k => 2 ^ k
  let prefixLaw : ∀ k,
      Fin (taoMediumPrimeModulus epsilon (H k)) ×
        (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
    ∑ b : Fin (H k) → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
  let information : ℕ → ℝ := fun k =>
    mutualInformation (prefixLaw k) / (H k : ℝ)
  let entropyRate : ℕ → ℝ := fun k =>
    shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon (H k)) / (H k : ℝ)
  let accumulatedCost : ℕ → ℝ := fun k =>
    ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
        (2 * (H k : ℝ)) +
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
  have hsum := taoLiouvillePairAlignedDyadicMutualInformation_sum_bound
    x omega a epsilon n hwindow
  have hstart : entropyRate 0 ≤ 2 * Real.log 2 := by
    have hidx : a.val - 1 + 1 = a.val :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt a.pos)
    have hidxR : ((a.val - 1 : ℕ) : ℝ) + 1 = (a.val : ℝ) := by
      exact_mod_cast hidx
    have h := taoLiouvillePairEntropyRate_le_two_log_two
      x omega a epsilon (a.val - 1) hwindow
    unfold taoLiouvillePairEntropyRate at h
    rw [hidx, hidxR] at h
    change shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon (H 0)) / (H 0 : ℝ) ≤ 2 * Real.log 2
    rw [show H 0 = a.val by simp [H]]
    exact h
  have hHn : 0 < H n := Nat.mul_pos a.pos (by positivity)
  have hend : 0 ≤ entropyRate n := by
    have hidx : H n - 1 + 1 = H n :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hHn)
    have hidxR : ((H n - 1 : ℕ) : ℝ) + 1 = (H n : ℝ) := by
      exact_mod_cast hidx
    have h := taoLiouvillePairEntropyRate_nonneg
      x omega a epsilon (H n - 1) hwindow
    unfold taoLiouvillePairEntropyRate at h
    rw [hidx, hidxR] at h
    convert h using 1 <;> simp [entropyRate, H]
  have hbudget := hsum
  change (∑ k ∈ Finset.range n, information k) ≤
      entropyRate 0 - entropyRate n +
        ∑ k ∈ Finset.range n, accumulatedCost k at hbudget
  linarith [hend, hstart]

/-- Finite-scale selection from Tao's actual aligned dyadic laws: among any
positive number of scales, one has normalized mutual information at most the
explicit entropy-plus-error budget divided by the number of scales, with an
arbitrarily small `1/n` slack. This is a finite statement and asserts no
vanishing limit until the displayed costs are controlled asymptotically. -/
theorem exists_taoLiouvillePairAlignedDyadic_small_information
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (n : ℕ)
    (hn : 0 < n)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    let H : ℕ → ℕ := fun k => a.val * 2 ^ k
    let q : ℕ → ℕ := fun k => 2 ^ k
    let prefixLaw : ∀ k,
        Fin (taoMediumPrimeModulus epsilon (H k)) ×
          (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
      ∑ b : Fin (H k) → Bool × Bool,
        taoLiouvillePairSplitJointDistribution
          x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
    let information : ℕ → ℝ := fun k =>
      mutualInformation (prefixLaw k) / (H k : ℝ)
    let accumulatedCost : ℕ → ℝ := fun k =>
      ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
          (2 * (H k : ℝ)) +
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
    ∃ k ∈ Finset.range n,
      information k ≤
        (2 * Real.log 2 +
          (∑ j ∈ Finset.range n, accumulatedCost j) + 1) / (n : ℝ) := by
  classical
  dsimp
  let H : ℕ → ℕ := fun k => a.val * 2 ^ k
  let q : ℕ → ℕ := fun k => 2 ^ k
  let prefixLaw : ∀ k,
      Fin (taoMediumPrimeModulus epsilon (H k)) ×
        (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
    ∑ b : Fin (H k) → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
  let entropyRate : ℕ → ℝ := fun k =>
    shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon (H k)) / (H k : ℝ)
  let information : ℕ → ℝ := fun k =>
    mutualInformation (prefixLaw k) / (H k : ℝ)
  let accumulatedCost : ℕ → ℝ := fun k =>
    ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
        (2 * (H k : ℝ)) +
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
  have hstep : ∀ k, entropyRate (k + 1) ≤
      entropyRate k - information k + accumulatedCost k := by
    intro k
    have h := taoLiouvillePairAlignedDyadicStep x omega a epsilon k hwindow
    convert h using 1 <;>
      simp [H, q, prefixLaw, entropyRate, information, accumulatedCost,
        Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm,
        two_mul] <;> ring_nf
  have hstart : entropyRate 0 ≤ 2 * Real.log 2 := by
    have hidx : a.val - 1 + 1 = a.val :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt a.pos)
    have hidxR : ((a.val - 1 : ℕ) : ℝ) + 1 = (a.val : ℝ) := by
      exact_mod_cast hidx
    have h := taoLiouvillePairEntropyRate_le_two_log_two
      x omega a epsilon (a.val - 1) hwindow
    unfold taoLiouvillePairEntropyRate at h
    rw [hidx, hidxR] at h
    change shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon (H 0)) / (H 0 : ℝ) ≤ 2 * Real.log 2
    rw [show H 0 = a.val by simp [H]]
    exact h
  have hHn : 0 < H n := Nat.mul_pos a.pos (by positivity)
  have hend : 0 ≤ entropyRate n := by
    have hidx : H n - 1 + 1 = H n :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hHn)
    have hidxR : ((H n - 1 : ℕ) : ℝ) + 1 = (H n : ℝ) := by
      exact_mod_cast hidx
    have h := taoLiouvillePairEntropyRate_nonneg
      x omega a epsilon (H n - 1) hwindow
    unfold taoLiouvillePairEntropyRate at h
    rw [hidx, hidxR] at h
    convert h using 1 <;> simp [entropyRate, H]
  let errorBudget : ℝ := ∑ j ∈ Finset.range n, accumulatedCost j
  let threshold : ℕ → ℝ := fun _ =>
    (2 * Real.log 2 + errorBudget + 1) / (n : ℝ)
  have herror_budget :
      (∑ j ∈ Finset.range n, accumulatedCost j) ≤ errorBudget := le_rfl
  have htotal : 2 * Real.log 2 + errorBudget <
      ∑ j ∈ Finset.range n, threshold j := by
    have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    have hsum : (∑ j ∈ Finset.range n, threshold j) =
        2 * Real.log 2 + errorBudget + 1 := by
      simp [threshold]
      field_simp [hnreal]
      <;> ring
    rw [hsum]
    linarith
  obtain ⟨k, hk, hsmall⟩ :=
    exists_scale_with_small_mutual_information hn
      (2 * Real.log 2) errorBudget entropyRate information accumulatedCost
      hstep hend hstart herror_budget threshold htotal
  refine ⟨k, hk, ?_⟩
  simpa [threshold, errorBudget, H, q, prefixLaw, information,
    accumulatedCost] using hsmall

/-- Quantitative version of the finite selector. If the cumulative absolute
conditional-translation error is at most `δ`, then some aligned scale has
normalized mutual information bounded by the initial entropy budget, the
per-scale `ε² log 4 / 2` residue cost, `δ`, and the finite `1/n` slack. -/
theorem exists_taoLiouvillePairAlignedDyadic_small_information_of_error_sum
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon delta : ℝ) (n : ℕ)
    (hn : 0 < n)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (herror :
      (∑ k ∈ Finset.range n,
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|) ≤ delta) :
    ∃ k ∈ Finset.range n,
      mutualInformation
          (fun ca : Fin (taoMediumPrimeModulus epsilon (a.val * 2 ^ k)) ×
              (Fin (a.val * 2 ^ k) → Bool × Bool) =>
            ∑ b : Fin (a.val * 2 ^ k) → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon (a.val * 2 ^ k) (2 ^ k)
                (ca.1, (ca.2, b))) /
          (a.val * 2 ^ k : ℝ) ≤
        (2 * Real.log 2 + (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
          delta + 1) / (n : ℝ) := by
  classical
  let H : ℕ → ℕ := fun k => a.val * 2 ^ k
  let q : ℕ → ℕ := fun k => 2 ^ k
  let prefixLaw : ∀ k,
      Fin (taoMediumPrimeModulus epsilon (H k)) ×
        (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
    ∑ b : Fin (H k) → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
  let information : ℕ → ℝ := fun k =>
    mutualInformation (prefixLaw k) / (H k : ℝ)
  let accumulatedCost : ℕ → ℝ := fun k =>
    ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
        (2 * (H k : ℝ)) +
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
  have hchosen := exists_taoLiouvillePairAlignedDyadic_small_information
    x omega a epsilon n hn hwindow
  dsimp [H, q, prefixLaw, information] at hchosen
  have hcost_each (k : ℕ) : accumulatedCost k ≤
      epsilon ^ 2 * Real.log 4 / 2 +
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (H k) (q k)| := by
    have hHpos : 0 < H k := Nat.mul_pos a.pos (by positivity)
    have hHreal : 0 < (H k : ℝ) := by exact_mod_cast hHpos
    have hden : 0 < 2 * (H k : ℝ) := by positivity
    have hfloor : (Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) ≤
        epsilon ^ 2 * (H k : ℝ) :=
      Nat.floor_le (by positivity)
    have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have hresidue :
        ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
            (2 * (H k : ℝ)) ≤ epsilon ^ 2 * Real.log 4 / 2 := by
      calc
        _ ≤ (epsilon ^ 2 * (H k : ℝ) * Real.log 4) /
            (2 * (H k : ℝ)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfloor hlog4)
            hden.le
        _ = epsilon ^ 2 * Real.log 4 / 2 := by
          field_simp [ne_of_gt hHreal]
          <;> ring
    have habs : 0 ≤ |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| := abs_nonneg _
    have hdenone : 1 ≤ 2 * (H k : ℝ) := by
      have hHone : (1 : ℝ) ≤ (H k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hHpos)
      linarith
    have htranslation :
        |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| /
          (2 * (H k : ℝ)) ≤
        |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| := by
      apply (div_le_iff₀ hden).2
      calc
        _ = |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| * 1 := by ring
        _ ≤ |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| * (2 * (H k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdenone habs
    dsimp [accumulatedCost]
    linarith
  have hcost_sum :
      (∑ k ∈ Finset.range n, accumulatedCost k) ≤
        (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) + delta := by
    calc
      _ ≤ ∑ k ∈ Finset.range n,
          (epsilon ^ 2 * Real.log 4 / 2 +
            |taoLiouvillePairSplitConditionalEntropyError
              x omega a epsilon (H k) (q k)|) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hcost_each k
      _ = (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
          ∑ k ∈ Finset.range n,
            |taoLiouvillePairSplitConditionalEntropyError
              x omega a epsilon (H k) (q k)| := by
        simp [Finset.sum_add_distrib]
      _ ≤ (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) + delta := by
        have herror' := add_le_add_left herror
          ((n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2))
        simpa [H, q] using herror'
  obtain ⟨k, hk, hsmall⟩ := hchosen
  have hnum : 2 * Real.log 2 +
      (∑ j ∈ Finset.range n, accumulatedCost j) + 1 ≤
      2 * Real.log 2 + (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
        delta + 1 := by
    linarith [hcost_sum]
  have hratio' :
      (2 * Real.log 2 +
        (∑ j ∈ Finset.range n, accumulatedCost j) + 1) / (n : ℝ) ≤
      (2 * Real.log 2 + (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
        delta + 1) / (n : ℝ) := by
    exact div_le_div_of_nonneg_right hnum (by positivity)
  refine ⟨k, hk, ?_⟩
  have hsmall' : information k ≤
      (2 * Real.log 2 +
        (∑ j ∈ Finset.range n, accumulatedCost j) + 1) / (n : ℝ) := by
    simpa [H, q, prefixLaw, information, accumulatedCost] using hsmall
  simpa [H, q, prefixLaw, information, accumulatedCost] using hsmall'.trans hratio'

/-- Tail version of the finite dyadic entropy-decrement selector. The
entropy-rate telescope starts at an arbitrary dyadic index, so the selected
information term lies in the requested tail interval. -/
theorem exists_taoLiouvillePairAlignedDyadic_small_information_on_tail
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon delta : ℝ)
    (start n : ℕ) (hn : 0 < n)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (herror :
      (∑ j ∈ Finset.range n,
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon
          (a.val * 2 ^ (start + j)) (2 ^ (start + j))|) ≤ delta) :
    ∃ j ∈ Finset.range n,
      mutualInformation
          (fun ca : Fin (taoMediumPrimeModulus epsilon
              (a.val * 2 ^ (start + j))) ×
              (Fin (a.val * 2 ^ (start + j)) → Bool × Bool) =>
            ∑ b : Fin (a.val * 2 ^ (start + j)) → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon (a.val * 2 ^ (start + j))
                (2 ^ (start + j)) (ca.1, (ca.2, b))) /
          (a.val * 2 ^ (start + j) : ℝ) ≤
        (2 * Real.log 2 + (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
          delta + 1) / (n : ℝ) := by
  classical
  let H : ℕ → ℕ := fun k => a.val * 2 ^ (start + k)
  let q : ℕ → ℕ := fun k => 2 ^ (start + k)
  let prefixLaw : ∀ k,
      Fin (taoMediumPrimeModulus epsilon (H k)) ×
        (Fin (H k) → Bool × Bool) → ℝ := fun k ca =>
    ∑ b : Fin (H k) → Bool × Bool,
      taoLiouvillePairSplitJointDistribution
        x omega a epsilon (H k) (q k) (ca.1, (ca.2, b))
  let entropyRate : ℕ → ℝ := fun k =>
    shannonEntropy (taoLiouvillePairBlockDistribution
      x omega a epsilon (H k)) / (H k : ℝ)
  let information : ℕ → ℝ := fun k =>
    mutualInformation (prefixLaw k) / (H k : ℝ)
  let accumulatedCost : ℕ → ℝ := fun k =>
    ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
        (2 * (H k : ℝ)) +
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| / (2 * (H k : ℝ))
  have hHpos (k : ℕ) : 0 < H k := Nat.mul_pos a.pos (by positivity)
  have hstep : ∀ k, entropyRate (k + 1) ≤
      entropyRate k - information k + accumulatedCost k := by
    intro k
    have h := taoLiouvillePairAlignedDyadicStep
      x omega a epsilon (start + k) hwindow
    have hindex' : a.val * 2 ^ (start + (k + 1)) =
        a.val * (2 ^ (start + k) * 2) := by
      simp only [Nat.add_succ, pow_succ]
    have hEntropyIndex' := congrArg
      (fun m : ℕ => shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon m)) hindex'
    convert h using 1 <;>
      simp [H, q, prefixLaw, entropyRate, information, accumulatedCost,
        Nat.add_assoc, Nat.pow_succ, Nat.cast_mul, hindex', hEntropyIndex', two_mul] <;>
      (first | assumption | ring | (field_simp <;> ring))
  have hstart : entropyRate 0 ≤ 2 * Real.log 2 := by
    have hidx : H 0 - 1 + 1 = H 0 :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (hHpos 0))
    have hidxR : ((H 0 - 1 : ℕ) : ℝ) + 1 = (H 0 : ℝ) := by
      exact_mod_cast hidx
    have h := taoLiouvillePairEntropyRate_le_two_log_two
      x omega a epsilon (H 0 - 1) hwindow
    unfold taoLiouvillePairEntropyRate at h
    rw [hidx, hidxR] at h
    simpa [entropyRate, H, hidx, Nat.cast_mul] using h
  have hend : 0 ≤ entropyRate n := by
    have hidx : H n - 1 + 1 = H n :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (hHpos n))
    have hidxR : ((H n - 1 : ℕ) : ℝ) + 1 = (H n : ℝ) := by
      exact_mod_cast hidx
    have h := taoLiouvillePairEntropyRate_nonneg
      x omega a epsilon (H n - 1) hwindow
    unfold taoLiouvillePairEntropyRate at h
    rw [hidx, hidxR] at h
    simpa [entropyRate, H, Nat.cast_mul] using h
  have hcost_each (k : ℕ) : accumulatedCost k ≤
      epsilon ^ 2 * Real.log 4 / 2 +
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (H k) (q k)| := by
    have hHreal : 0 < (H k : ℝ) := by exact_mod_cast hHpos k
    have hden : 0 < 2 * (H k : ℝ) := by positivity
    have hfloor : (Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) ≤
        epsilon ^ 2 * (H k : ℝ) := Nat.floor_le (by positivity)
    have hlog4 : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have hresidue :
        ((Nat.floor (epsilon ^ 2 * (H k : ℝ)) : ℝ) * Real.log 4) /
            (2 * (H k : ℝ)) ≤ epsilon ^ 2 * Real.log 4 / 2 := by
      calc
        _ ≤ (epsilon ^ 2 * (H k : ℝ) * Real.log 4) /
            (2 * (H k : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hfloor hlog4) hden.le
        _ = epsilon ^ 2 * Real.log 4 / 2 := by
          field_simp [ne_of_gt hHreal]
          <;> ring
    have habs : 0 ≤ |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (H k) (q k)| := abs_nonneg _
    have hdenone : 1 ≤ 2 * (H k : ℝ) := by
      have hHone : (1 : ℝ) ≤ (H k : ℝ) :=
        by exact_mod_cast (Nat.succ_le_of_lt (hHpos k))
      linarith
    have htranslation :
        |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| /
          (2 * (H k : ℝ)) ≤
        |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| := by
      apply (div_le_iff₀ hden).2
      calc
        _ = |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| * 1 := by ring
        _ ≤ |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (H k) (q k)| * (2 * (H k : ℝ)) :=
          mul_le_mul_of_nonneg_left hdenone habs
    dsimp [accumulatedCost]
    linarith
  have hcost_sum :
      (∑ k ∈ Finset.range n, accumulatedCost k) ≤
        (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) + delta := by
    calc
      _ ≤ ∑ k ∈ Finset.range n,
          (epsilon ^ 2 * Real.log 4 / 2 +
            |taoLiouvillePairSplitConditionalEntropyError
              x omega a epsilon (H k) (q k)|) := by
        apply Finset.sum_le_sum
        intro k hk
        exact hcost_each k
      _ = (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
          ∑ k ∈ Finset.range n,
            |taoLiouvillePairSplitConditionalEntropyError
              x omega a epsilon (H k) (q k)| := by
        simp [Finset.sum_add_distrib]
      _ ≤ (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) + delta := by
        have herror' := add_le_add_left herror
          ((n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2))
        simpa [H, q] using herror'
  let errorBudget : ℝ :=
    (n : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) + delta
  let threshold : ℕ → ℝ := fun _ =>
    (2 * Real.log 2 + errorBudget + 1) / (n : ℝ)
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  have htotal : 2 * Real.log 2 + errorBudget <
      ∑ j ∈ Finset.range n, threshold j := by
    have hsum : (∑ j ∈ Finset.range n, threshold j) =
        2 * Real.log 2 + errorBudget + 1 := by
      simp [threshold]
      field_simp [hnreal]
      <;> ring
    rw [hsum]
    linarith
  obtain ⟨j, hj, hsmall⟩ :=
    exists_scale_with_small_mutual_information (n := n) hn
      (2 * Real.log 2) errorBudget entropyRate information accumulatedCost
      hstep hend hstart hcost_sum threshold htotal
  refine ⟨j, hj, ?_⟩
  simpa [information, H, prefixLaw, threshold, errorBudget,
    add_assoc, add_comm, add_left_comm] using hsmall

/-- Contracting out a prefix of any length from the generalized triple law
recovers the same residue/tail marginal as the equal-length split law. This
is an exact finite identity, with the conditioning residue unchanged. -/
theorem taoLiouvillePairGeneralSplit_tailLaw_eq_splitLaw
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H H₁ q : ℕ) :
    (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool) =>
      ∑ a' : Fin H₁ → Bool × Bool,
        taoLiouvillePairGeneralSplitJointDistribution
          x omega a epsilon H H₁ H q (cb.1, (a', cb.2))) =
    (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool) =>
      ∑ b : Fin H → Bool × Bool,
        taoLiouvillePairSplitJointDistribution
          x omega a epsilon H q (cb.1, (b, cb.2))) := by
  classical
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let residue (n : ℕ) := taoMediumPrimeResidue epsilon H n
  let prefixBlock (n : ℕ) := taoLiouvillePairBlock a H₁ n
  let tail (n : ℕ) := taoLiouvillePairBlock a H (n + q)
  let basePrefix (n : ℕ) := taoLiouvillePairBlock a H n
  have hcontract :
      (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ a' : Fin H₁ → Bool × Bool,
          taoLiouvillePairGeneralSplitJointDistribution
            x omega a epsilon H H₁ H q (cb.1, (a', cb.2))) =
        (fun cb => weightedDistribution samples
          (fun n => (residue n, tail n)) weight cb) := by
    funext cb
    change (∑ a' : Fin H₁ → Bool × Bool,
        weightedDistribution samples
          (fun n => (residue n, (prefixBlock n, tail n))) weight
          (cb.1, (a', cb.2))) =
      weightedDistribution samples (fun n => (residue n, tail n))
        weight cb
    exact congrFun (weightedDistribution_contract_middle
      samples residue prefixBlock tail weight) cb
  have hsplitContract :
      (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool,
          taoLiouvillePairSplitJointDistribution
            x omega a epsilon H q (cb.1, (b, cb.2))) =
        (fun cb => weightedDistribution samples
          (fun n => (residue n, tail n)) weight cb) := by
    funext cb
    change (∑ b : Fin H → Bool × Bool,
        weightedDistribution samples
          (fun n => (residue n, (basePrefix n, tail n))) weight
          (cb.1, (b, cb.2))) =
      weightedDistribution samples (fun n => (residue n, tail n))
        weight cb
    exact congrFun (weightedDistribution_contract_middle
      samples residue basePrefix tail weight) cb
  exact hcontract.trans hsplitContract.symm

/-- Aligned finite entropy bound with the translation mismatch isolated as an
absolute error. Together with the pointwise conditional-entropy convergence
theorem below, this gives the fixed-scale asymptotic form of the split
inequality, while leaving any growing-scale uniformity as a separate task. -/
theorem taoLiouvillePairAlignedSplit_conditional_entropy_bound
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hH : H = a.val * q)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a (H + H)) (taoLogWindowWeight x omega)) ≤
      let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
      let prefixLaw := fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))
      shannonEntropy (firstMarginal p) +
        2 * shannonEntropy (secondMarginal prefixLaw) +
        |conditionalEntropySecond
            (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool, p (cb.1, (b, cb.2))) -
          conditionalEntropySecond prefixLaw| := by
  classical
  dsimp
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
  let prefixLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) → ℝ :=
    fun ca => ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))
  let tailLaw : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) → ℝ :=
    fun cb => ∑ b : Fin H → Bool × Bool, p (cb.1, (b, cb.2))
  have hweight_nonneg : ∀ n ∈ samples, 0 ≤ weight n := by
    intro n hn
    dsimp [weight, taoLogWindowWeight, samples,
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow]
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact div_nonneg (by positivity) (taoLogWindowMass_pos x omega hwindow).le
  have hp_nonneg : ∀ state, 0 ≤ p state := by
    intro state
    change 0 ≤ weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n,
        (taoLiouvillePairBlock a H n, taoLiouvillePairBlock a H (n + q))))
      weight state
    exact weightedDistribution_nonneg samples _ weight hweight_nonneg state
  have hp_sum : ∑ state, p state = 1 := by
    change (∑ state, weightedDistribution samples
      (fun n => (taoMediumPrimeResidue epsilon H n,
        (taoLiouvillePairBlock a H n, taoLiouvillePairBlock a H (n + q))))
      weight state) = 1
    rw [weightedDistribution_sum_eq_sum_weights]
    exact taoLogWindowWeight_sum_eq_one x omega hwindow
  have hprefix_nonneg (ca : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool)) : 0 ≤ prefixLaw ca := by
    dsimp [prefixLaw]
    exact Finset.sum_nonneg fun b _ => hp_nonneg (ca.1, (ca.2, b))
  have hprefix_total : ∑ ca, prefixLaw ca = 1 := by
    calc
      ∑ ca, prefixLaw ca =
          ∑ cab : (Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool)) × (Fin H → Bool × Bool),
            p (cab.1.1, (cab.1.2, cab.2)) := by
        simp [prefixLaw, Fintype.sum_prod_type]
      _ = ∑ cab : Fin (taoMediumPrimeModulus epsilon H) ×
            ((Fin H → Bool × Bool) × (Fin H → Bool × Bool)), p cab :=
          Equiv.sum_comp
            (Equiv.prodAssoc (Fin (taoMediumPrimeModulus epsilon H))
              (Fin H → Bool × Bool) (Fin H → Bool × Bool)) p
      _ = 1 := hp_sum
  have hprefix_mi_nonneg := mutualInformation_nonneg
    prefixLaw hprefix_nonneg hprefix_total
  have hinformation : mutualInformation prefixLaw =
      shannonEntropy (secondMarginal prefixLaw) -
        conditionalEntropySecond prefixLaw :=
    mutualInformation_eq_entropy_sub_conditional prefixLaw hprefix_nonneg
  have hdecrement := taoLiouvillePairAlignedSplit_entropy_decrement
    x omega a epsilon H q hH hwindow
  change shannonEntropy (weightedDistribution samples
      (taoLiouvillePairBlock a (H + H)) weight) ≤
    shannonEntropy (firstMarginal p) +
      shannonEntropy (secondMarginal prefixLaw) -
        mutualInformation prefixLaw + conditionalEntropySecond tailLaw at hdecrement
  rw [hinformation] at hdecrement
  have herr := le_abs_self
    (conditionalEntropySecond tailLaw - conditionalEntropySecond prefixLaw)
  change shannonEntropy (weightedDistribution samples
      (taoLiouvillePairBlock a (H + H)) weight) ≤
    shannonEntropy (firstMarginal p) +
      2 * shannonEntropy (secondMarginal prefixLaw) +
        |conditionalEntropySecond tailLaw - conditionalEntropySecond prefixLaw|
  linarith [hprefix_mi_nonneg]

/-- Exact finite block entropy subadditivity for the common-dilation λ/λ
specialization. The length-`H₁+H₂` block is re-encoded as its prefix and the
tail beginning at `n+q`; the latter law is still sampled on the original
logarithmic window. No translation-invariance error is hidden in this identity. -/
theorem taoLiouvillePairBlock_entropy_subadd
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H₁ H₂ q : ℕ)
    (hH₁ : H₁ = a.val * q)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a (H₁ + H₂)) (taoLogWindowWeight x omega)) ≤
      shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (taoLiouvillePairBlock a H₁) (taoLogWindowWeight x omega)) +
      shannonEntropy (weightedDistribution
        (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
        (fun n => taoLiouvillePairBlock a H₂ (n + q))
        (taoLogWindowWeight x omega)) := by
  classical
  let samples := InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight := taoLogWindowWeight x omega
  let splitObs := fun n =>
    (taoLiouvillePairBlock a H₁ n, taoLiouvillePairBlock a H₂ (n + q))
  let splitLaw := weightedDistribution samples splitObs weight
  let fullLaw := weightedDistribution samples (taoLiouvillePairBlock a (H₁ + H₂)) weight
  let prefixLaw := weightedDistribution samples (taoLiouvillePairBlock a H₁) weight
  let tailLaw := weightedDistribution samples
    (fun n => taoLiouvillePairBlock a H₂ (n + q)) weight
  let e := pairBlockSplitEquiv H₁ H₂
  have hobs :
      (fun n => e (taoLiouvillePairBlock a (H₁ + H₂) n)) = splitObs := by
    funext n
    exact taoLiouvillePairBlock_split a H₁ H₂ n q hH₁
  have hsplit : splitLaw = fun state => fullLaw (e.symm state) := by
    change weightedDistribution samples splitObs weight =
      fun state => weightedDistribution samples
        (taoLiouvillePairBlock a (H₁ + H₂)) weight
          ((pairBlockSplitEquiv H₁ H₂).symm state)
    rw [← hobs]
    exact weightedDistribution_map_equiv samples
      (taoLiouvillePairBlock a (H₁ + H₂)) weight (pairBlockSplitEquiv H₁ H₂)
  have hentropy : shannonEntropy splitLaw = shannonEntropy fullLaw := by
    rw [hsplit]
    exact shannonEntropy_recode fullLaw (pairBlockSplitEquiv H₁ H₂)
  have hfirst : firstMarginal splitLaw = prefixLaw := by
    change firstMarginal (weightedDistribution samples
      (fun n => (taoLiouvillePairBlock a H₁ n,
        taoLiouvillePairBlock a H₂ (n + q))) weight) =
      weightedDistribution samples (taoLiouvillePairBlock a H₁) weight
    exact weightedDistribution_firstMarginal samples
      (taoLiouvillePairBlock a H₁)
      (fun n => taoLiouvillePairBlock a H₂ (n + q)) weight
  have hsecond : secondMarginal splitLaw = tailLaw := by
    change secondMarginal (weightedDistribution samples
      (fun n => (taoLiouvillePairBlock a H₁ n,
        taoLiouvillePairBlock a H₂ (n + q))) weight) =
      weightedDistribution samples (fun n => taoLiouvillePairBlock a H₂ (n + q)) weight
    exact weightedDistribution_secondMarginal samples
      (taoLiouvillePairBlock a H₁)
      (fun n => taoLiouvillePairBlock a H₂ (n + q)) weight
  have hweight_nonneg : ∀ n ∈ samples, 0 ≤ weight n := by
    intro n hn
    dsimp [weight, taoLogWindowWeight]
    have hnpos := (Finset.mem_filter.mp hn).2.1
    have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
    exact div_nonneg (by positivity) (taoLogWindowMass_pos x omega hwindow).le
  have hsplit_nonneg : ∀ state, 0 ≤ splitLaw state :=
    weightedDistribution_nonneg samples splitObs weight hweight_nonneg
  have hsplit_sum : ∑ state, splitLaw state = 1 := by
    change (∑ state, weightedDistribution samples splitObs weight state) = 1
    rw [weightedDistribution_sum_eq_sum_weights]
    exact taoLogWindowWeight_sum_eq_one x omega hwindow
  have hsub := shannonEntropy_joint_le_marginals splitLaw hsplit_nonneg hsplit_sum
  rw [hfirst, hsecond] at hsub
  rw [← hentropy]
  simpa [two_mul] using hsub

/-- Normalized dyadic block subadditivity with the translation term kept
explicit. The only required alignment is that the prefix length is a multiple
of the common dilation; replacing the shifted-tail entropy by the unshifted
one requires a separate translation estimate. -/
theorem taoLiouvillePairBlockEntropyRate_dyadic_subadd
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hH : H = a.val * q) (hHpos : 0 < H)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon (2 * H)) / (2 * H : ℝ) ≤
      (shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) / (H : ℝ) +
        shannonEntropy (taoLiouvillePairShiftedBlockDistribution
          x omega a H q) / (H : ℝ)) / 2 := by
  have hsub := taoLiouvillePairBlock_entropy_subadd
    x omega a H H q hH hwindow
  have hlength : H + H = 2 * H := by omega
  rw [hlength] at hsub
  have hsub' :
      shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon (2 * H)) ≤
        shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) +
        shannonEntropy (taoLiouvillePairShiftedBlockDistribution
          x omega a H q) := by
    simpa [taoLiouvillePairBlockDistribution_eq_weighted,
      taoLiouvillePairShiftedBlockDistribution] using hsub
  have hdenom : 0 < (2 * H : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hHpos)
  have hdiv := div_le_div_of_nonneg_right hsub' hdenom.le
  have hscale :
      (shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) +
        shannonEntropy (taoLiouvillePairShiftedBlockDistribution
          x omega a H q)) / (2 * H : ℝ) =
      (shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) / (H : ℝ) +
        shannonEntropy (taoLiouvillePairShiftedBlockDistribution
          x omega a H q) / (H : ℝ)) / 2 := by
    have hHreal : (H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hHpos)
    field_simp [hHreal]
    <;> ring
  exact hdiv.trans_eq hscale
/-- At each fixed aligned block length, dyadic entropy-rate subadditivity has
vanishing positive error as the logarithmic window grows. The statement keeps
block length fixed; it supplies no uniform threshold for a growing length. -/
theorem tendsto_taoLiouvillePairDyadicEntropyRate_positive_excess
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H q : ℕ)
    (hH : H = a.val * q) (hHpos : 0 < H) :
    Tendsto (fun x => max 0
      (shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon (2 * H)) / (2 * H : ℝ) -
        shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) / (H : ℝ))) atTop (nhds 0) := by
  have hqpos : 0 < q := by
    by_contra hq
    have hqzero : q = 0 := Nat.eq_zero_of_not_pos hq
    rw [hqzero] at hH
    simp at hH
    omega
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have htail := tendsto_taoLiouvillePairShiftedBlockEntropy_difference
    omega homega_atTop homega_lower homega_upper a epsilon H q
  let tailError : ℝ → ℝ := fun x =>
    |shannonEntropy (taoLiouvillePairShiftedBlockDistribution
        x omega a H q) -
      shannonEntropy (taoLiouvillePairBlockDistribution
        x omega a epsilon H)| / (2 * H : ℝ)
  have hdenom : 0 < (2 * H : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by decide : 0 < 2) hHpos)
  have herror : Tendsto tailError atTop (nhds 0) := by
    dsimp [tailError]
    simpa using htail.div_const (2 * (H : ℝ))
  have hupper : ∀ᶠ x in atTop,
      max 0 (shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon (2 * H)) / (2 * H : ℝ) -
        shannonEntropy (taoLiouvillePairBlockDistribution
          x omega a epsilon H) / (H : ℝ)) ≤ tailError x := by
    filter_upwards [hwindow] with x hx
    have hsub := taoLiouvillePairBlockEntropyRate_dyadic_subadd
      x omega a epsilon H q hH hHpos hx
    have hrate :
        shannonEntropy (taoLiouvillePairBlockDistribution
            x omega a epsilon (2 * H)) / (2 * H : ℝ) -
          shannonEntropy (taoLiouvillePairBlockDistribution
            x omega a epsilon H) / (H : ℝ) ≤
        (shannonEntropy (taoLiouvillePairShiftedBlockDistribution
            x omega a H q) / (H : ℝ) -
          shannonEntropy (taoLiouvillePairBlockDistribution
            x omega a epsilon H) / (H : ℝ)) / 2 := by
      linarith
    have hscale :
        (shannonEntropy (taoLiouvillePairShiftedBlockDistribution
            x omega a H q) / (H : ℝ) -
          shannonEntropy (taoLiouvillePairBlockDistribution
            x omega a epsilon H) / (H : ℝ)) / 2 =
        (shannonEntropy (taoLiouvillePairShiftedBlockDistribution
            x omega a H q) -
          shannonEntropy (taoLiouvillePairBlockDistribution
            x omega a epsilon H)) / (2 * H : ℝ) := by
      have hHreal : (H : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hHpos)
      field_simp [hHreal]
      <;> ring
    have habs :
        (shannonEntropy (taoLiouvillePairShiftedBlockDistribution
            x omega a H q) -
          shannonEntropy (taoLiouvillePairBlockDistribution
            x omega a epsilon H)) / (2 * H : ℝ) ≤ tailError x := by
      dsimp [tailError]
      exact div_le_div_of_nonneg_right (le_abs_self _ ) hdenom.le
    exact max_le (by positivity) (hrate.trans (hscale ▸ habs))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds herror
  · filter_upwards with x
    exact le_max_left _ _
  · exact hupper

/-- Conditional entropy of the block given the medium-prime residue is stable
under each fixed shift. The proof combines the already established fixed-law
entropy and mutual-information continuity through the exact finite identity
`I(X;Y) = H(X) - H(X | Y)`. It is pointwise in the block size and shift. -/
theorem tendsto_taoLiouvillePairShiftedConditionalEntropy_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H h : ℕ) :
    Tendsto (fun x =>
      |conditionalEntropySecond
          (fun ry : Fin (taoMediumPrimeModulus epsilon H) ×
            (Fin H → Bool × Bool) =>
            taoLiouvillePairShiftedJointDistribution
              x omega a epsilon H h (ry.2, ry.1)) -
        conditionalEntropySecond
          (fun ry : Fin (taoMediumPrimeModulus epsilon H) ×
            (Fin H → Bool × Bool) =>
            taoLiouvillePairJointDistribution
              x omega a epsilon H (ry.2, ry.1))|) atTop (nhds 0) := by
  let shiftedLaw : ℝ →
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ :=
    fun x => taoLiouvillePairShiftedJointDistribution x omega a epsilon H h
  let unshiftedLaw : ℝ →
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) → ℝ :=
    fun x => taoLiouvillePairJointDistribution x omega a epsilon H
  let shiftedBlock : ℝ → (Fin H → Bool × Bool) → ℝ :=
    fun x => taoLiouvillePairShiftedBlockDistribution x omega a H h
  let unshiftedBlock : ℝ → (Fin H → Bool × Bool) → ℝ :=
    fun x => taoLiouvillePairBlockDistribution x omega a epsilon H
  let shiftedConditional : ℝ → ℝ := fun x =>
    conditionalEntropySecond (fun ry : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) => shiftedLaw x (ry.2, ry.1))
  let unshiftedConditional : ℝ → ℝ := fun x =>
    conditionalEntropySecond (fun ry : Fin (taoMediumPrimeModulus epsilon H) ×
      (Fin H → Bool × Bool) => unshiftedLaw x (ry.2, ry.1))
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have hshifted_cond : ∀ᶠ x in atTop,
      shiftedConditional x = shannonEntropy (shiftedBlock x) -
        mutualInformation (shiftedLaw x) := by
    filter_upwards [hwindow] with x hx
    have hid := mutualInformation_eq_firstMarginalEntropy_sub_conditional
      (shiftedLaw x)
      (fun state => taoLiouvillePairShiftedJointDistribution_nonneg
        x omega a epsilon H h hx state)
    rw [← taoLiouvillePairShiftedBlockDistribution_eq_firstMarginal
      x omega a epsilon H h] at hid
    change mutualInformation (shiftedLaw x) =
      shannonEntropy (shiftedBlock x) - shiftedConditional x at hid
    linarith [hid]
  have hunshifted_cond : ∀ᶠ x in atTop,
      unshiftedConditional x = shannonEntropy (unshiftedBlock x) -
        mutualInformation (unshiftedLaw x) := by
    filter_upwards [hwindow] with x hx
    have hid := mutualInformation_eq_firstMarginalEntropy_sub_conditional
      (unshiftedLaw x)
      (fun state => taoLiouvillePairJointDistribution_nonneg
        x omega a epsilon H hx state)
    change mutualInformation (unshiftedLaw x) =
      shannonEntropy (unshiftedBlock x) - unshiftedConditional x at hid
    linarith [hid]
  have hblock := tendsto_taoLiouvillePairShiftedBlockEntropy_difference
    omega homega_atTop homega_lower homega_upper a epsilon H h
  have hinformation := tendsto_taoLiouvillePairShiftedJointMutualInformation_difference
    omega homega_atTop homega_lower homega_upper a epsilon H h
  have herror : Tendsto (fun x =>
      |shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x)| +
        |mutualInformation (shiftedLaw x) - mutualInformation (unshiftedLaw x)|)
      atTop (nhds 0) := by
    simpa [shiftedBlock, unshiftedBlock, shiftedLaw, unshiftedLaw, add_zero] using
      hblock.add hinformation
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds herror
  · filter_upwards with x
    exact abs_nonneg _
  · filter_upwards [hshifted_cond, hunshifted_cond] with x hshift hcbase
    have hdiff : shiftedConditional x - unshiftedConditional x =
        (shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x)) -
          (mutualInformation (shiftedLaw x) - mutualInformation (unshiftedLaw x)) := by
      rw [hshift, hcbase]
      ring
    rw [hdiff]
    calc
      _ = |(shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x)) +
          -(mutualInformation (shiftedLaw x) - mutualInformation (unshiftedLaw x))| := by
            rw [sub_eq_add_neg]
      _ ≤ |shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x)| +
          |mutualInformation (shiftedLaw x) - mutualInformation (unshiftedLaw x)| := by
            calc
              _ ≤ |shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x)| +
                    |-(mutualInformation (shiftedLaw x) - mutualInformation (unshiftedLaw x))| :=
                abs_add_le
                  (shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x))
                  (-(mutualInformation (shiftedLaw x) -
                    mutualInformation (unshiftedLaw x)))
              _ = |shannonEntropy (shiftedBlock x) - shannonEntropy (unshiftedBlock x)| +
                    |mutualInformation (shiftedLaw x) - mutualInformation (unshiftedLaw x)| := by
                rw [abs_neg]

/-- In the actual three-variable split law, the tail is conditioned on the
unshifted residue. Translating the sample index shifts that residue by a
finite cyclic permutation, which preserves conditional entropy. Consequently,
for every fixed block length and shift the tail and prefix conditional
entropies differ by a quantity tending to zero. This statement remains
pointwise in `H,q`; it does not provide the uniformity in growing scales
needed by Tao's theorem. -/
theorem tendsto_taoLiouvillePairSplit_conditionalEntropy_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H q : ℕ) :
    Tendsto (fun x =>
      |conditionalEntropySecond
          (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon H q (rb.1, (b, rb.2))) -
        conditionalEntropySecond
          (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon H q (rb.1, (rb.2, b)))|)
      atTop (nhds 0) := by
  let samples (x : ℝ) :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega
  let weight (x : ℝ) := taoLogWindowWeight x omega
  let residue (n : ℕ) := taoMediumPrimeResidue epsilon H n
  let prefixBlock (n : ℕ) := taoLiouvillePairBlock a H n
  let tail (n : ℕ) := taoLiouvillePairBlock a H (n + q)
  let shiftEquiv := finResidueTranslationEquiv
    (taoMediumPrimeModulus epsilon H) q (taoMediumPrimeModulus_pos epsilon H)
  let splitLaw (x : ℝ) :=
    taoLiouvillePairSplitJointDistribution x omega a epsilon H q
  let shiftedConditionalLaw (x : ℝ) :
      Fin (taoMediumPrimeModulus epsilon H) × (Fin H → Bool × Bool) → ℝ :=
    fun rb => taoLiouvillePairShiftedJointDistribution
      x omega a epsilon H q (rb.2, rb.1)
  let unshiftedConditionalLaw (x : ℝ) :
      Fin (taoMediumPrimeModulus epsilon H) × (Fin H → Bool × Bool) → ℝ :=
    fun rb => taoLiouvillePairJointDistribution
      x omega a epsilon H (rb.2, rb.1)
  have htail_joint (x : ℝ) :
      (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool,
          splitLaw x (rb.1, (b, rb.2))) =
      (fun rb => shiftedConditionalLaw x
        (shiftEquiv rb.1, rb.2)) := by
    funext rb
    change (∑ b : Fin H → Bool × Bool,
        weightedDistribution (samples x)
          (fun n => (residue n, (prefixBlock n, tail n))) (weight x)
          (rb.1, (b, rb.2))) =
      weightedDistribution (samples x)
        (fun n => (tail n, residue (n + q))) (weight x)
          (rb.2, shiftEquiv rb.1)
    have hcontract := weightedDistribution_contract_middle (samples x)
      residue prefixBlock tail (weight x)
    have hcontract' := congrFun hcontract (rb.1, rb.2)
    rw [hcontract']
    let e : (Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool)) ≃
        ((Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :=
      (Equiv.prodComm _ _).trans
        (Equiv.prodCongr (Equiv.refl _) shiftEquiv)
    have hobs :
        (fun n => e (residue n, tail n)) =
          (fun n => (tail n, residue (n + q))) := by
      funext n
      simp [e, shiftEquiv, residue, tail,
        taoMediumPrimeResidue_add_eq_translation]
    rw [← hobs]
    rw [weightedDistribution_map_equiv]
    simp [e, shiftEquiv]
  have hprefix_joint (x : ℝ) :
      (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool,
          splitLaw x (rb.1, (rb.2, b))) =
      unshiftedConditionalLaw x := by
    funext rb
    change (∑ b : Fin H → Bool × Bool,
        weightedDistribution (samples x)
        (fun n => (residue n, (prefixBlock n, tail n))) (weight x)
          (rb.1, (rb.2, b))) =
      weightedDistribution (samples x)
        (fun n => (prefixBlock n, residue n)) (weight x) (rb.2, rb.1)
    have hcontract := weightedDistribution_contract_last (samples x)
      residue prefixBlock tail (weight x)
    have hcontract' := congrFun hcontract (rb.1, rb.2)
    rw [hcontract']
    let e : (Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool)) ≃
        ((Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :=
      Equiv.prodComm _ _
    have hobs :
        (fun n => e (residue n, prefixBlock n)) =
          (fun n => (prefixBlock n, residue n)) := by
      funext n
      rfl
    rw [← hobs]
    rw [weightedDistribution_map_equiv]
    simp [e]
  have htail_entropy (x : ℝ) :
      conditionalEntropySecond
        (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
            (Fin H → Bool × Bool) =>
          ∑ b : Fin H → Bool × Bool,
            splitLaw x (rb.1, (b, rb.2))) =
      conditionalEntropySecond (shiftedConditionalLaw x) := by
    rw [htail_joint x]
    exact conditionalEntropySecond_recode_first
      (shiftedConditionalLaw x) shiftEquiv.symm
  have hprefix_entropy (x : ℝ) :
      conditionalEntropySecond
        (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
            (Fin H → Bool × Bool) =>
          ∑ b : Fin H → Bool × Bool,
            splitLaw x (rb.1, (rb.2, b))) =
      conditionalEntropySecond (unshiftedConditionalLaw x) := by
    rw [hprefix_joint x]
  have hfixed := tendsto_taoLiouvillePairShiftedConditionalEntropy_difference
    omega homega_atTop homega_lower homega_upper a epsilon H q
  have hrewrite :
      (fun x =>
        |conditionalEntropySecond
            (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool,
                splitLaw x (rb.1, (b, rb.2))) -
          conditionalEntropySecond
            (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool,
                splitLaw x (rb.1, (rb.2, b)))|) =
      (fun x =>
        |conditionalEntropySecond (shiftedConditionalLaw x) -
          conditionalEntropySecond (unshiftedConditionalLaw x)|) := by
    funext x
    rw [htail_entropy x, hprefix_entropy x]
  rw [hrewrite]
  simpa [shiftedConditionalLaw, unshiftedConditionalLaw] using hfixed

/-- For a fixed conditioning residue and block length `H`, the tail block in
the generalized split has the same limiting conditional entropy as the
unshifted length-`H` block, regardless of the prefix length. -/
theorem tendsto_taoLiouvillePairGeneralSplit_tailConditionalEntropy_difference
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H H₁ q : ℕ) :
    Tendsto (fun x =>
      |conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ a' : Fin H₁ → Bool × Bool,
              taoLiouvillePairGeneralSplitJointDistribution
                x omega a epsilon H H₁ H q (cb.1, (a', cb.2))) -
        conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon H q (cb.1, (cb.2, b)))|)
      atTop (nhds 0) := by
  have hreplace :
      (fun x =>
        |conditionalEntropySecond
            (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ a' : Fin H₁ → Bool × Bool,
                taoLiouvillePairGeneralSplitJointDistribution
                  x omega a epsilon H H₁ H q (cb.1, (a', cb.2))) -
          conditionalEntropySecond
            (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool,
                taoLiouvillePairSplitJointDistribution
                  x omega a epsilon H q (cb.1, (cb.2, b)))|) =
      (fun x =>
        |conditionalEntropySecond
            (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool,
                taoLiouvillePairSplitJointDistribution
                  x omega a epsilon H q (rb.1, (b, rb.2))) -
          conditionalEntropySecond
            (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool,
                taoLiouvillePairSplitJointDistribution
                  x omega a epsilon H q (rb.1, (rb.2, b)))|) := by
    funext x
    have h := congrArg conditionalEntropySecond
      (taoLiouvillePairGeneralSplit_tailLaw_eq_splitLaw
        x omega a epsilon H H₁ q)
    exact congrArg (fun v => |v - conditionalEntropySecond
      (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
        (Fin H → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool,
          taoLiouvillePairSplitJointDistribution
            x omega a epsilon H q (rb.1, (rb.2, b)))|) h
  rw [hreplace]
  exact tendsto_taoLiouvillePairSplit_conditionalEntropy_difference
    omega homega_atTop homega_lower homega_upper a epsilon H q

/-- **Asymptotic fixed-residue entropy decrement for arbitrary prefixes.**
For fixed block parameters, the entropy of the concatenation is eventually
bounded by the residue entropy, the prefix entropy minus its mutual
information with that residue, the base-block conditional entropy, and any
chosen positive tolerance. The convergence threshold remains pointwise in
`H₁,q`; this theorem does not assert growing-scale uniformity. -/
theorem eventually_taoLiouvillePairGeneralSplit_information_decrement_bound
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H H₁ q : ℕ)
    (hH₁ : H₁ = a.val * q)
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    ∀ᶠ x in atTop,
      let p := taoLiouvillePairGeneralSplitJointDistribution
        x omega a epsilon H H₁ H q
      let prefixLaw := fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
          (Fin H₁ → Bool × Bool) =>
        ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b))
      shannonEntropy (weightedDistribution
          (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
          (taoLiouvillePairBlock a (H₁ + H)) (taoLogWindowWeight x omega)) ≤
        shannonEntropy (firstMarginal p) +
          shannonEntropy (secondMarginal prefixLaw) -
            mutualInformation prefixLaw +
          conditionalEntropySecond
            (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool,
                taoLiouvillePairSplitJointDistribution
                  x omega a epsilon H q (cb.1, (cb.2, b))) + tolerance := by
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have herror := tendsto_taoLiouvillePairGeneralSplit_tailConditionalEntropy_difference
    omega homega_atTop homega_lower homega_upper a epsilon H H₁ q
  have hsmall : ∀ᶠ x in atTop,
      |conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ a' : Fin H₁ → Bool × Bool,
              taoLiouvillePairGeneralSplitJointDistribution
                x omega a epsilon H H₁ H q (cb.1, (a', cb.2))) -
        conditionalEntropySecond
          (fun cb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon H q (cb.1, (cb.2, b)))| < tolerance :=
    herror.eventually (Iio_mem_nhds htolerance)
  filter_upwards [hwindow, hsmall] with x hx hsmallx
  have hbound := taoLiouvillePairGeneralSplit_information_decrement
    x omega a epsilon H H₁ H q hH₁ hx
  have hsmall_upper := (abs_lt.mp hsmallx).2
  dsimp at hbound hsmall_upper ⊢
  linarith

/-- For each fixed aligned block length and every positive tolerance, the
finite entropy-decrement bound holds eventually with the tail conditional
entropy replaced by the prefix conditional entropy. The tolerance is not
uniform in the block length, so this is not yet Tao's growing-scale estimate. -/
theorem eventually_taoLiouvillePairAlignedSplit_conditional_entropy_bound
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (H q : ℕ) (hH : H = a.val * q)
    (tolerance : ℝ) (htolerance : 0 < tolerance) :
    ∀ᶠ x in atTop,
      shannonEntropy (weightedDistribution
          (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
          (taoLiouvillePairBlock a (H + H)) (taoLogWindowWeight x omega)) ≤
        let p := taoLiouvillePairSplitJointDistribution x omega a epsilon H q
        shannonEntropy (firstMarginal p) +
          2 * shannonEntropy (secondMarginal
            (fun ca : Fin (taoMediumPrimeModulus epsilon H) ×
                (Fin H → Bool × Bool) =>
              ∑ b : Fin H → Bool × Bool, p (ca.1, (ca.2, b)))) + tolerance := by
  have hwindow :=
    InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
      omega homega_atTop homega_lower homega_upper
  have herror := tendsto_taoLiouvillePairSplit_conditionalEntropy_difference
    omega homega_atTop homega_lower homega_upper a epsilon H q
  have hsmall : ∀ᶠ x in atTop,
      |conditionalEntropySecond
          (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon H q (rb.1, (b, rb.2))) -
        conditionalEntropySecond
          (fun rb : Fin (taoMediumPrimeModulus epsilon H) ×
              (Fin H → Bool × Bool) =>
            ∑ b : Fin H → Bool × Bool,
              taoLiouvillePairSplitJointDistribution
                x omega a epsilon H q (rb.1, (rb.2, b)))| < tolerance :=
    herror.eventually (Iio_mem_nhds htolerance)
  filter_upwards [hwindow, hsmall] with x hx hsmallx
  have hbound := taoLiouvillePairAlignedSplit_conditional_entropy_bound
    x omega a epsilon H q hH hx
  dsimp at hbound ⊢
  linarith

/-- A diagonal growth lemma: pointwise convergence of a countable family of
errors allows a scale tending to infinity, bounded by any prescribed
integer-valued cap tending to infinity, along which the selected error still
tends to zero. -/
theorem exists_growing_bounded_scale_with_vanishing_error
    (error : ℕ → ℝ → ℝ)
    (herror : ∀ n, Tendsto (fun x => |error n x|) atTop (nhds 0))
    (cap : ℝ → ℕ) (hcap : Tendsto cap atTop atTop) :
    ∃ scale : ℝ → ℕ,
      (∀ x, scale x ≤ cap x) ∧
      Tendsto scale atTop atTop ∧
      Tendsto (fun x => |error (scale x) x|) atTop (nhds 0) := by
  classical
  have hthreshold_exists (n : ℕ) :
      ∃ T : ℝ, ∀ x, T ≤ x → |error n x| < 1 / ((n : ℝ) + 1) := by
    have hpositive : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have heventually : ∀ᶠ x : ℝ in atTop,
        |error n x| < 1 / ((n : ℝ) + 1) :=
      (herror n).eventually (Iio_mem_nhds hpositive)
    rw [Filter.eventually_atTop] at heventually
    exact heventually
  let threshold : ℕ → ℝ := fun n => Classical.choose (hthreshold_exists n)
  have hthreshold (n : ℕ) (x : ℝ) (hx : threshold n ≤ x) :
      |error n x| < 1 / ((n : ℝ) + 1) :=
    Classical.choose_spec (hthreshold_exists n) x hx
  let scale : ℝ → ℕ := fun x =>
    Nat.findGreatest (fun n => threshold n ≤ x) (cap x)
  have hscale_le (x : ℝ) : scale x ≤ cap x :=
    Nat.findGreatest_le (cap x)
  have hscale_tendsto : Tendsto scale atTop atTop := by
    apply tendsto_atTop.2
    intro n
    have hT : ∀ᶠ x : ℝ in atTop, threshold n ≤ x :=
      Filter.eventually_atTop.2 ⟨threshold n, fun _ hx => hx⟩
    have hC : ∀ᶠ x : ℝ in atTop, n ≤ cap x :=
      (Filter.tendsto_atTop.1 hcap) n
    filter_upwards [hT, hC] with x hTx hCx
    exact Nat.le_findGreatest hCx hTx
  have hscale_pos : ∀ᶠ x : ℝ in atTop, 0 < scale x := by
    have h := (Filter.tendsto_atTop.1 hscale_tendsto) 1
    filter_upwards [h] with x hx
    exact lt_of_lt_of_le Nat.zero_lt_one hx
  have herror_bound : ∀ᶠ x : ℝ in atTop,
      |error (scale x) x| ≤ ((scale x : ℝ) + 1)⁻¹ := by
    filter_upwards [hscale_pos] with x hx
    have hnz : scale x ≠ 0 := Nat.ne_of_gt hx
    have hT : threshold (scale x) ≤ x := by
      dsimp [scale]
      exact Nat.findGreatest_of_ne_zero rfl hnz
    have h := hthreshold (scale x) x hT
    have hbound :
        1 / ((scale x : ℝ) + 1) = ((scale x : ℝ) + 1)⁻¹ := by
      rw [one_div]
    exact (le_of_lt h).trans_eq hbound
  have hscale_real : Tendsto (fun x => (scale x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hscale_tendsto
  have hdenominator : Tendsto (fun x => (scale x : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) hscale_real
  have hinverse : Tendsto (fun x => ((scale x : ℝ) + 1)⁻¹)
      atTop (nhds 0) := tendsto_inv_atTop_zero.comp hdenominator
  refine ⟨scale, hscale_le, hscale_tendsto, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hinverse
    (Filter.Eventually.of_forall fun x => abs_nonneg _)
    herror_bound

/-- Choose a growing number of *dyadic* scales, bounded by an arbitrary cap
tending to infinity, for which the cumulative conditional-translation error
over all preceding Tao splits tends to zero. This uses the actual lengths
`H_k = a * 2^k` and shifts `q_k = 2^k` that occur in the entropy decrement. -/
theorem exists_growing_tao_dyadic_scale_with_vanishing_cumulative_translation_error_under_cap
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (cap : ℝ → ℕ)
    (hcap : Tendsto cap atTop atTop) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      (∀ x, scale x ≤ cap x) ∧
      Tendsto (fun x =>
        ∑ k ∈ Finset.range (scale x),
          |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|)
        atTop (nhds 0) := by
  let cumulativeError : ℕ → ℝ → ℝ := fun n x =>
    ∑ k ∈ Finset.range n,
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|
  have hnonneg (n : ℕ) (x : ℝ) : 0 ≤ cumulativeError n x := by
    dsimp [cumulativeError]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  have herror (n : ℕ) :
      Tendsto (fun x => |cumulativeError n x|) atTop (nhds 0) := by
    have hsum : Tendsto (fun x => cumulativeError n x) atTop (nhds 0) := by
      have hzero : (∑ k ∈ Finset.range n, (0 : ℝ)) = 0 := by simp
      rw [← hzero]
      refine tendsto_finsetSum (Finset.range n) fun k hk => ?_
      simpa [taoLiouvillePairSplitConditionalEntropyError] using
        tendsto_taoLiouvillePairSplit_conditionalEntropy_difference
          omega homega_atTop homega_lower homega_upper a epsilon
          (a.val * 2 ^ k) (2 ^ k)
    have habs : (fun x => |cumulativeError n x|) =
        fun x => cumulativeError n x := by
      funext x
      exact abs_of_nonneg (hnonneg n x)
    rw [habs]
    exact hsum
  obtain ⟨scale, hscale_cap, hscale, herr⟩ :=
    exists_growing_bounded_scale_with_vanishing_error
      cumulativeError herror cap hcap
  refine ⟨scale, hscale, hscale_cap, ?_⟩
  have hsum : Tendsto (fun x => cumulativeError (scale x) x)
      atTop (nhds 0) := by
    convert herr using 1
    funext x
    exact (abs_of_nonneg (hnonneg (scale x) x)).symm
  simpa [cumulativeError] using hsum

/-- Dyadic cumulative-error schedule under the square-root logarithmic cap.
The cap tends to infinity, so the number of available dyadic indices grows,
and the cumulative conditional-entropy translation error vanishes. This
index cap does not bound the actual shift `2 ^ k` by the logarithmic-window
mass; the separate growing-shift total-variation estimate uses a different,
non-dyadic schedule. -/
theorem exists_growing_tao_dyadic_sublog_scale_with_vanishing_cumulative_translation_error
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      (∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x)))) ∧
      Tendsto (fun x =>
        ∑ k ∈ Finset.range (scale x),
          |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|)
        atTop (nhds 0) := by
  let cap : ℝ → ℕ := fun x =>
    Nat.floor (Real.sqrt (Real.log (omega x)))
  have hlog : Tendsto (fun x => Real.log (omega x)) atTop atTop :=
    Real.tendsto_log_atTop.comp homega_atTop
  have hroot : Tendsto (fun x => Real.sqrt (Real.log (omega x))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hcap : Tendsto cap atTop atTop := by
    change Tendsto (fun x => Nat.floor (Real.sqrt (Real.log (omega x)))) atTop atTop
    convert (tendsto_nat_floor_atTop.comp hroot) using 1 <;> rfl
  obtain ⟨scale, hscale, hscale_cap, herr⟩ :=
    exists_growing_tao_dyadic_scale_with_vanishing_cumulative_translation_error_under_cap
      omega homega_atTop homega_lower homega_upper a epsilon cap hcap
  exact ⟨scale, hscale, hscale_cap, herr⟩

/-- Asymptotic dyadic entropy-decrement selection for the actual Tao laws.
The selected normalized mutual information is eventually below an envelope
whose limit is `ε² log 4 / 2`.  This is the precise fixed-`ε` consequence of
the finite telescoping argument; sending `ε` to zero and deriving the paper's
correlation conclusion remain separate steps. -/
theorem exists_taoLiouvillePair_dyadic_information_envelope
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∃ scale selected : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      (∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x)))) ∧
      Tendsto selected atTop atTop ∧
      Tendsto (fun x =>
        (2 * Real.log 2 + ((scale x / 2 : ℕ) : ℝ) *
            (epsilon ^ 2 * Real.log 4 / 2) +
          (∑ k ∈ Finset.range (scale x),
            |taoLiouvillePairSplitConditionalEntropyError
              x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|) + 1) /
          ((scale x / 2 : ℕ) : ℝ))
        atTop (nhds (epsilon ^ 2 * Real.log 4 / 2)) ∧
      (∀ᶠ x in atTop,
        scale x / 2 ≤ selected x ∧ selected x < scale x ∧
        mutualInformation
            (fun ca : Fin (taoMediumPrimeModulus epsilon
                (a.val * 2 ^ selected x)) ×
                (Fin (a.val * 2 ^ selected x) → Bool × Bool) =>
              ∑ b : Fin (a.val * 2 ^ selected x) → Bool × Bool,
                taoLiouvillePairSplitJointDistribution
                  x omega a epsilon (a.val * 2 ^ selected x) (2 ^ selected x)
                  (ca.1, (ca.2, b))) /
            (a.val * 2 ^ selected x : ℝ) ≤
          (2 * Real.log 2 + ((scale x / 2 : ℕ) : ℝ) *
              (epsilon ^ 2 * Real.log 4 / 2) +
            (∑ k ∈ Finset.range (scale x),
              |taoLiouvillePairSplitConditionalEntropyError
                x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|) + 1) /
            ((scale x / 2 : ℕ) : ℝ)) := by
  classical
  obtain ⟨scale, hscale, hscale_cap, herror⟩ :=
    exists_growing_tao_dyadic_sublog_scale_with_vanishing_cumulative_translation_error
      omega homega_atTop homega_lower homega_upper a epsilon
  let errorSum : ℝ → ℝ := fun x =>
    ∑ k ∈ Finset.range (scale x),
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|
  have herrorSum : Tendsto errorSum atTop (nhds 0) := by
    simpa [errorSum] using herror
  let half : ℝ → ℕ := fun x => scale x / 2
  have hhalf : Tendsto half atTop atTop := by
    apply tendsto_atTop.2
    intro N
    have hN := (Filter.tendsto_atTop.1 hscale) (2 * N)
    filter_upwards [hN] with x hx
    dsimp [half]
    omega
  have hhalf_pos : ∀ᶠ x in atTop, 0 < half x := by
    have h := (Filter.tendsto_atTop.1 hhalf) 1
    filter_upwards [h] with x hx
    exact lt_of_lt_of_le Nat.zero_lt_one hx
  let window : ℝ → Prop := fun x =>
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty
  let information : ℝ → ℕ → ℝ := fun x k =>
    mutualInformation
      (fun ca : Fin (taoMediumPrimeModulus epsilon (a.val * 2 ^ k)) ×
          (Fin (a.val * 2 ^ k) → Bool × Bool) =>
        ∑ b : Fin (a.val * 2 ^ k) → Bool × Bool,
          taoLiouvillePairSplitJointDistribution
            x omega a epsilon (a.val * 2 ^ k) (2 ^ k)
            (ca.1, (ca.2, b))) /
      (a.val * 2 ^ k : ℝ)
  have hwindow : ∀ᶠ x in atTop, window x := by
    simpa [window] using
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.eventually_logarithmicWindow_nonempty
        omega homega_atTop homega_lower homega_upper
  have htail_error (x : ℝ) :
      (∑ j ∈ Finset.range (half x),
        |taoLiouvillePairSplitConditionalEntropyError
          x omega a epsilon (a.val * 2 ^ (half x + j))
            (2 ^ (half x + j))|) ≤ errorSum x := by
    let tailError : ℕ → ℝ := fun k =>
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (a.val * 2 ^ k) (2 ^ k)|
    have hdouble : half x + half x ≤ scale x := by
      dsimp [half]
      omega
    have hsplit :
        (∑ j ∈ Finset.range (half x + half x), tailError j) =
          (∑ j ∈ Finset.range (half x), tailError j) +
            ∑ j ∈ Finset.range (half x), tailError (half x + j) := by
      rw [Finset.sum_range_add]
    have hprefix_nonneg :
        0 ≤ ∑ j ∈ Finset.range (half x), tailError j :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have htail_le_double :
        (∑ j ∈ Finset.range (half x), tailError (half x + j)) ≤
          ∑ j ∈ Finset.range (half x + half x), tailError j := by
      rw [hsplit]
      exact le_add_of_nonneg_left hprefix_nonneg
    have hdouble_le_total :
        (∑ j ∈ Finset.range (half x + half x), tailError j) ≤
          ∑ j ∈ Finset.range (scale x), tailError j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr hdouble)
      intro j hj hnot
      exact abs_nonneg _
    calc
      _ = ∑ j ∈ Finset.range (half x), tailError (half x + j) := by
        rfl
      _ ≤ ∑ j ∈ Finset.range (half x + half x), tailError j := htail_le_double
      _ ≤ errorSum x := by simpa [errorSum, tailError, two_mul] using hdouble_le_total
  let threshold : ℝ → ℝ := fun x =>
    (2 * Real.log 2 + (half x : ℝ) * (epsilon ^ 2 * Real.log 4 / 2) +
      errorSum x + 1) / (half x : ℝ)
  have hselect (x : ℝ) (hx : 0 < half x) (hw : window x) :
      ∃ j ∈ Finset.range (half x),
        information x (half x + j) ≤ threshold x := by
    have h := exists_taoLiouvillePairAlignedDyadic_small_information_on_tail
      x omega a epsilon (errorSum x) (half x) (half x) hx hw (htail_error x)
    simpa [information, threshold] using h
  let selected : ℝ → ℕ := fun x =>
    if hx : 0 < half x then
      if hw : window x then
        half x + Classical.choose (hselect x hx hw)
      else 0
    else 0
  have hselected : ∀ᶠ x in atTop,
      half x ≤ selected x ∧ selected x < scale x ∧
        information x (selected x) ≤ threshold x := by
    filter_upwards [hhalf_pos, hwindow] with x hx hw
    have hspec := Classical.choose_spec (hselect x hx hw)
    rcases hspec with ⟨hj, hinfo⟩
    have hjlt : Classical.choose (hselect x hx hw) < half x :=
      Finset.mem_range.mp hj
    refine ⟨?_, ?_, ?_⟩
    · simp [selected, hx, hw]
    · have hselected_lt :
          half x + Classical.choose (hselect x hx hw) <
            half x + half x := Nat.add_lt_add_left hjlt _
      have hhalf_double : half x + half x ≤ scale x := by
        dsimp [half]
        omega
      have hselected_lt' : selected x < scale x := by
        simpa [selected, hx, hw] using
          lt_of_lt_of_le hselected_lt hhalf_double
      exact hselected_lt'
    · simpa [selected, information, threshold, hx, hw] using hinfo
  have hselected_atTop : Tendsto selected atTop atTop := by
    apply tendsto_atTop.2
    intro N
    have hN := (Filter.tendsto_atTop.1 hhalf) N
    filter_upwards [hN, hselected] with x hx hsel
    exact le_trans hx hsel.1
  have hhalf_real : Tendsto (fun x => (half x : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hhalf
  have hinverse : Tendsto (fun x => ((half x : ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hhalf_real
  have hfactor : Tendsto (fun x => 2 * Real.log 2 + errorSum x + 1)
      atTop (nhds (2 * Real.log 2 + 1)) := by
    simpa [add_assoc, add_comm, add_left_comm] using
      (tendsto_const_nhds (x := 2 * Real.log 2 + 1)).add herrorSum
  have hproduct : Tendsto
      (fun x => (2 * Real.log 2 + errorSum x + 1) * ((half x : ℝ)⁻¹))
      atTop (nhds 0) := by
    simpa using hfactor.mul hinverse
  let residueCost : ℝ := epsilon ^ 2 * Real.log 4 / 2
  have hthreshold_eq : ∀ᶠ x in atTop,
      threshold x = residueCost +
        (2 * Real.log 2 + errorSum x + 1) * ((half x : ℝ)⁻¹) := by
    filter_upwards [hhalf_pos] with x hx
    have hxreal : 0 < (half x : ℝ) := by exact_mod_cast hx
    dsimp [threshold, residueCost]
    field_simp [ne_of_gt hxreal]
    <;> ring
  have hthreshold : Tendsto threshold atTop (nhds residueCost) := by
    apply (Filter.tendsto_congr' hthreshold_eq).2
    simpa [residueCost] using
      (tendsto_const_nhds (x := residueCost)).add hproduct
  refine ⟨scale, selected, hscale, hscale_cap, hselected_atTop, ?_, ?_⟩
  · simpa [threshold, errorSum, residueCost, half] using hthreshold
  · filter_upwards [hselected] with x hx
    simpa [information, threshold, errorSum, half] using hx

/-- Choose an aligned block length tending to infinity but bounded by a
constant multiple of `log ω(x)`, along which the actual split-law translation
error tends to zero. This diagonalizes the fixed-block continuity theorem;
it does not assert the mutual-information decrement or the correlation
conclusion. -/
theorem exists_growing_tao_scale_with_vanishing_translation_error
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      Tendsto (fun x => a.val * (scale x + 1)) atTop atTop ∧
      (∀ x, a.val * (scale x + 1) ≤
        a.val * (Nat.floor (Real.log (omega x)) + 1)) ∧
      Tendsto (fun x => |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (a.val * (scale x + 1)) (scale x + 1)|)
        atTop (nhds 0) := by
  let cap : ℝ → ℕ := fun x => Nat.floor (Real.log (omega x))
  have hlog : Tendsto (fun x => Real.log (omega x)) atTop atTop :=
    Real.tendsto_log_atTop.comp homega_atTop
  have hcap : Tendsto cap atTop atTop := by
    change Tendsto (fun x => Nat.floor (Real.log (omega x))) atTop atTop
    convert (tendsto_nat_floor_atTop.comp hlog) using 1 <;> rfl
  let error : ℕ → ℝ → ℝ := fun k x =>
    taoLiouvillePairSplitConditionalEntropyError
      x omega a epsilon (a.val * (k + 1)) (k + 1)
  have herror (k : ℕ) : Tendsto (fun x => |error k x|) atTop (nhds 0) := by
    simpa [error, taoLiouvillePairSplitConditionalEntropyError] using
      tendsto_taoLiouvillePairSplit_conditionalEntropy_difference
        omega homega_atTop homega_lower homega_upper a epsilon
        (a.val * (k + 1)) (k + 1)
  obtain ⟨scale, hscale_cap, hscale, herror_scale⟩ :=
    exists_growing_bounded_scale_with_vanishing_error error herror cap hcap
  have hblock : Tendsto (fun x => a.val * (scale x + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    have hN := (Filter.tendsto_atTop.1 hscale) N
    filter_upwards [hN] with x hx
    have hmul : scale x + 1 ≤ a.val * (scale x + 1) :=
      Nat.le_mul_of_pos_left _ a.pos
    exact le_trans hx (le_trans (Nat.le_succ (scale x)) hmul)
  have hblock_bound (x : ℝ) :
      a.val * (scale x + 1) ≤ a.val * (cap x + 1) := by
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hscale_cap x) 1)
  refine ⟨scale, hscale, hblock, ?_, ?_⟩
  · intro x
    exact hblock_bound x
  · simpa [error, cap] using herror_scale

/-- Choose an aligned scale tending to infinity below `a log ω(x)` such that
the sum of conditional translation errors over every preceding scale also
tends to zero. This supplies simultaneous control for a finite telescoping
range selected by the diagonal schedule, but leaves the per-scale
mutual-information estimate to be proved. -/
theorem exists_growing_tao_scale_with_vanishing_cumulative_translation_error_under_cap
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) (cap : ℝ → ℕ)
    (hcap : Tendsto cap atTop atTop) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      Tendsto (fun x => a.val * (scale x + 1)) atTop atTop ∧
      (∀ x, scale x ≤ cap x) ∧
      Tendsto (fun x =>
        ∑ k ∈ Finset.range (scale x),
          |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (a.val * (k + 1)) (k + 1)|)
        atTop (nhds 0) := by
  let cumulativeError : ℕ → ℝ → ℝ := fun n x =>
    ∑ k ∈ Finset.range n,
      |taoLiouvillePairSplitConditionalEntropyError
        x omega a epsilon (a.val * (k + 1)) (k + 1)|
  have hnonneg (n : ℕ) (x : ℝ) : 0 ≤ cumulativeError n x := by
    dsimp [cumulativeError]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _
  have herror (n : ℕ) :
      Tendsto (fun x => |cumulativeError n x|) atTop (nhds 0) := by
    have hsum : Tendsto (fun x => cumulativeError n x) atTop (nhds 0) := by
      have hzero : (∑ k ∈ Finset.range n, (0 : ℝ)) = 0 := by simp
      rw [← hzero]
      refine tendsto_finsetSum (Finset.range n) fun k hk => ?_
      exact tendsto_taoLiouvillePairSplit_conditionalEntropy_difference
        omega homega_atTop homega_lower homega_upper a epsilon
        (a.val * (k + 1)) (k + 1)
    have heq : (fun x => |cumulativeError n x|) =
        fun x => cumulativeError n x := by
      funext x
      exact abs_of_nonneg (hnonneg n x)
    rw [heq]
    exact hsum
  obtain ⟨scale, hscale_cap, hscale, herror_scale⟩ :=
    exists_growing_bounded_scale_with_vanishing_error
      cumulativeError herror cap hcap
  have hblock : Tendsto (fun x => a.val * (scale x + 1)) atTop atTop := by
    apply tendsto_atTop.2
    intro N
    have hN := (Filter.tendsto_atTop.1 hscale) N
    filter_upwards [hN] with x hx
    have hmul : scale x + 1 ≤ a.val * (scale x + 1) :=
      Nat.le_mul_of_pos_left _ a.pos
    exact le_trans hx (le_trans (Nat.le_succ (scale x)) hmul)
  have hsum : Tendsto (fun x => cumulativeError (scale x) x)
      atTop (nhds 0) := by
    convert herror_scale using 1
    funext x
    exact (abs_of_nonneg (hnonneg (scale x) x)).symm
  exact ⟨scale, hscale, hblock, hscale_cap, by
    simpa [cumulativeError] using hsum⟩

/-- Choose an aligned scale below `⌊log ω(x)⌋` for which the cumulative
conditional-translation error vanishes. The cap-parametric construction above
is retained so later refinements can impose stricter sublogarithmic caps. -/
theorem exists_growing_tao_scale_with_vanishing_cumulative_translation_error
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      Tendsto (fun x => a.val * (scale x + 1)) atTop atTop ∧
      (∀ x, a.val * (scale x + 1) ≤
        a.val * (Nat.floor (Real.log (omega x)) + 1)) ∧
      Tendsto (fun x =>
        ∑ k ∈ Finset.range (scale x),
          |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (a.val * (k + 1)) (k + 1)|)
        atTop (nhds 0) := by
  let cap : ℝ → ℕ := fun x => Nat.floor (Real.log (omega x))
  have hlog : Tendsto (fun x => Real.log (omega x)) atTop atTop :=
    Real.tendsto_log_atTop.comp homega_atTop
  have hcap : Tendsto cap atTop atTop := by
    change Tendsto (fun x => Nat.floor (Real.log (omega x))) atTop atTop
    convert (tendsto_nat_floor_atTop.comp hlog) using 1 <;> rfl
  obtain ⟨scale, hscale, hblock, hscale_cap, herror⟩ :=
    exists_growing_tao_scale_with_vanishing_cumulative_translation_error_under_cap
      omega homega_atTop homega_lower homega_upper a epsilon cap hcap
  refine ⟨scale, hscale, hblock, ?_, herror⟩
  intro x
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (hscale_cap x) 1)

/-- Choose a growing aligned scale below `⌊√(log ω(x))⌋` while the sum of
conditional-translation errors over all preceding scales tends to zero. This
stricter cap is the scale range for which the alphabet-uniform translation
bound can later be combined with the logarithmic-window mass asymptotic. -/
theorem exists_growing_tao_sublog_scale_with_vanishing_cumulative_translation_error
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      Tendsto (fun x => a.val * (scale x + 1)) atTop atTop ∧
      (∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x)))) ∧
      Tendsto (fun x =>
        ∑ k ∈ Finset.range (scale x),
          |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (a.val * (k + 1)) (k + 1)|)
        atTop (nhds 0) := by
  let cap : ℝ → ℕ := fun x =>
    Nat.floor (Real.sqrt (Real.log (omega x)))
  have hlog : Tendsto (fun x => Real.log (omega x)) atTop atTop :=
    Real.tendsto_log_atTop.comp homega_atTop
  have hroot : Tendsto (fun x => Real.sqrt (Real.log (omega x))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hcap : Tendsto cap atTop atTop := by
    change Tendsto (fun x => Nat.floor (Real.sqrt (Real.log (omega x)))) atTop atTop
    convert (tendsto_nat_floor_atTop.comp hroot) using 1 <;> rfl
  obtain ⟨scale, hscale, hblock, hscale_cap, herror⟩ :=
    exists_growing_tao_scale_with_vanishing_cumulative_translation_error_under_cap
      omega homega_atTop homega_lower homega_upper a epsilon cap hcap
  exact ⟨scale, hscale, hblock, hscale_cap, herror⟩

/-- A square-root-capped shift eventually fits inside Tao's logarithmic
window. The endpoint assumptions imply `x/ω(x) ≤ x/2` eventually, while the
shift is at most `√x + 1 ≤ x/2`; hence the lower endpoint plus the shift
remains below the upper endpoint. -/
theorem eventually_sqrt_capped_shift_fits_logWindow
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (scale : ℝ → ℕ)
    (hscale : ∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x)))) :
    ∀ᶠ x in atTop,
      Nat.floor (x / omega x) < Nat.floor x ∧
        Nat.floor (x / omega x) + (scale x + 1) ≤ Nat.floor x := by
  have homega_two : ∀ᶠ x in atTop, (2 : ℝ) ≤ omega x :=
    homega_atTop.eventually (Ici_mem_atTop 2)
  have hx_large : ∀ᶠ x in atTop, (8 : ℝ) ≤ x :=
    Filter.eventually_atTop.2 ⟨8, fun _ hx => hx⟩
  filter_upwards [homega_upper, homega_two, hx_large]
    with x hup htwo hx8
  have hxpos : 0 < x := by linarith
  have hωpos : 0 < omega x := by linarith
  have hωle : omega x ≤ x := hup
  have hlog_le_x : Real.log (omega x) ≤ x := by
    calc
      Real.log (omega x) ≤ Real.log x := Real.log_le_log hωpos hωle
      _ ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
      _ ≤ x := by linarith
  have hroot_le : Real.sqrt (Real.log (omega x)) ≤ Real.sqrt x :=
    Real.sqrt_le_sqrt hlog_le_x
  have hscale_real : (scale x : ℝ) ≤ Real.sqrt (Real.log (omega x)) := by
    calc
      (scale x : ℝ) ≤ (Nat.floor
          (Real.sqrt (Real.log (omega x))) : ℝ) := by exact_mod_cast hscale x
      _ ≤ Real.sqrt (Real.log (omega x)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hroot_x : Real.sqrt x ≤ x / 2 - 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [hx8]
  have hshift_real : ((scale x + 1 : ℕ) : ℝ) ≤ x / 2 := by
    have hcast : ((scale x + 1 : ℕ) : ℝ) = (scale x : ℝ) + 1 := by norm_num
    rw [hcast]
    linarith [hscale_real, hroot_le, hroot_x]
  have hshift_floor : scale x + 1 ≤ Nat.floor (x / 2) :=
    (Nat.le_floor_iff (by positivity : 0 ≤ x / 2)).2 (by exact_mod_cast hshift_real)
  have hratio : x / omega x ≤ x / 2 := by
    apply (div_le_iff₀ hωpos).2
    nlinarith [htwo, hxpos]
  have hlow_floor : Nat.floor (x / omega x) ≤ Nat.floor (x / 2) :=
    Nat.floor_mono hratio
  have hdouble_floor : 2 * Nat.floor (x / 2) ≤ Nat.floor x := by
    apply (Nat.le_floor_iff hxpos.le).2
    have hfloor : (Nat.floor (x / 2) : ℝ) ≤ x / 2 := Nat.floor_le (by positivity)
    push_cast
    nlinarith [hfloor]
  have hsum : Nat.floor (x / omega x) + (scale x + 1) ≤ Nat.floor x := by
    calc
      Nat.floor (x / omega x) + (scale x + 1) ≤
          Nat.floor (x / 2) + Nat.floor (x / 2) := by omega
      _ = 2 * Nat.floor (x / 2) := by omega
      _ ≤ Nat.floor x := hdouble_floor
  exact ⟨by omega, hsum⟩

/-- A scale bounded by `⌊√log ω(x)⌋` has translation size `scale+1` that is
negligible relative to the logarithmic-window mass. This verifies the rate
hypothesis needed by the alphabet-uniform total-variation theorem. -/
theorem tendsto_sqrt_capped_scale_div_logWindowMass
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (scale : ℝ → ℕ)
    (hscale : ∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x)))) :
    Tendsto (fun x => ((scale x + 1 : ℕ) : ℝ) /
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega, 1 / (n : ℝ))) atTop (nhds 0) := by
  let logOmega : ℝ → ℝ := fun x => Real.log (omega x)
  let mass : ℝ → ℝ := fun x =>
    ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega, 1 / (n : ℝ)
  have hlog : Tendsto logOmega atTop atTop := by
    exact Real.tendsto_log_atTop.comp homega_atTop
  have hroot : Tendsto (fun x => Real.sqrt (logOmega x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have hsmall : Tendsto (fun x => (4 : ℝ) / Real.sqrt (logOmega x))
      atTop (nhds 0) := by
    have hinv : Tendsto (fun x => (Real.sqrt (logOmega x))⁻¹)
        atTop (nhds 0) := tendsto_inv_atTop_zero.comp hroot
    simpa [div_eq_mul_inv] using (tendsto_const_nhds.mul hinv :
      Tendsto (fun x => 4 * (Real.sqrt (logOmega x))⁻¹)
        atTop (nhds (4 * 0)))
  have hbound : ∀ᶠ x in atTop,
      ((scale x + 1 : ℕ) : ℝ) / mass x ≤
        4 / Real.sqrt (logOmega x) := by
    filter_upwards [hlog.eventually (Ici_mem_atTop 4),
      homega_lower, homega_upper] with x hy hlo hup
    have hx : 1 ≤ x := le_trans hlo hup
    have hmass_near :=
      InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logWindowMass_near_log_omega
        x omega hx hlo hup
    have hy_nonneg : 0 ≤ logOmega x := by dsimp [logOmega]; linarith
    have hroot_nonneg : 0 ≤ Real.sqrt (logOmega x) := Real.sqrt_nonneg _
    have hroot_sq : (Real.sqrt (logOmega x)) ^ 2 = logOmega x :=
      Real.sq_sqrt hy_nonneg
    have hroot_ge_two : 2 ≤ Real.sqrt (logOmega x) := by
      nlinarith [hroot_sq]
    have hscale_real : (scale x : ℝ) ≤ Real.sqrt (logOmega x) := by
      calc
        (scale x : ℝ) ≤ (Nat.floor (Real.sqrt (logOmega x)) : ℝ) := by
          exact_mod_cast hscale x
        _ ≤ Real.sqrt (logOmega x) := Nat.floor_le hroot_nonneg
    have hnum : ((scale x + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt (logOmega x) := by
      have hcast : ((scale x + 1 : ℕ) : ℝ) = (scale x : ℝ) + 1 := by
        norm_num
      rw [hcast]
      nlinarith [hscale_real, hroot_ge_two]
    have hden : logOmega x / 2 ≤ mass x := by
      dsimp [logOmega, mass]
      have h := hmass_near.1
      linarith
    have hden_pos : 0 < logOmega x / 2 := by linarith
    have hmass_pos : 0 < mass x := lt_of_lt_of_le hden_pos hden
    have hroot_pos : 0 < Real.sqrt (logOmega x) :=
      lt_of_lt_of_le (by norm_num) hroot_ge_two
    have hproduct :
        ((scale x + 1 : ℕ) : ℝ) * Real.sqrt (logOmega x) ≤
          2 * (Real.sqrt (logOmega x)) ^ 2 :=
      by simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hnum hroot_nonneg
    apply (div_le_div_iff₀ hmass_pos hroot_pos).2
    nlinarith [hproduct, hden, hroot_sq]
  have hmass_nonneg (x : ℝ) : 0 ≤ mass x := by
    dsimp [mass]
    exact Finset.sum_nonneg fun n _ =>
      div_nonneg (by positivity) (Nat.cast_nonneg n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsmall
    (Filter.Eventually.of_forall fun x =>
      div_nonneg (Nat.cast_nonneg _) (hmass_nonneg x))
    hbound

/-- Apply the uniform translation estimate along a square-root-capped scale.
The fit condition is explicit because it is a separate endpoint property of
the logarithmic window; once it holds, the scale schedule itself supplies the
required vanishing shift-to-mass ratio. -/
theorem tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_sqrt_capped_scale
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ)
    (block scale : ℝ → ℕ)
    (hscale : ∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x))))
    (hfit : ∀ᶠ x in atTop,
      Nat.floor (x / omega x) < Nat.floor x ∧
        Nat.floor (x / omega x) + (scale x + 1) ≤ Nat.floor x) :
    Tendsto (fun x =>
      ∑ target,
        |taoLiouvillePairShiftedJointDistribution
            x omega a epsilon (block x) (scale x + 1) target -
          taoLiouvillePairJointDistribution
            x omega a epsilon (block x) target|)
      atTop (nhds 0) := by
  have hrate := tendsto_sqrt_capped_scale_div_logWindowMass
    omega homega_atTop homega_lower homega_upper scale hscale
  exact tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_growing_block_and_shift
    omega homega_atTop homega_lower homega_upper a epsilon block
    (fun x => scale x + 1) hfit (by simpa using hrate)

/-- **Constructive growing-scale translation package.** One scale schedule
simultaneously grows, stays below `√log ω(x)`, has vanishing cumulative
conditional-translation error, fits the logarithmic window, and gives
total-variation convergence for the actual growing block `a(scale+1)`. This
closes the growing-alphabet translation step; the per-scale mutual-information
decrement and the paper's affine/correlation reductions remain separate. -/
theorem exists_growing_tao_scale_with_cumulative_error_and_l1_translation
    (omega : ℝ → ℝ)
    (homega_atTop : Tendsto omega atTop atTop)
    (homega_lower : ∀ᶠ x in atTop, 1 ≤ omega x)
    (homega_upper : ∀ᶠ x in atTop, omega x ≤ x)
    (a : ℕ+) (epsilon : ℝ) :
    ∃ scale : ℝ → ℕ,
      Tendsto scale atTop atTop ∧
      Tendsto (fun x => a.val * (scale x + 1)) atTop atTop ∧
      (∀ x, scale x ≤ Nat.floor (Real.sqrt (Real.log (omega x)))) ∧
      Tendsto (fun x =>
        ∑ k ∈ Finset.range (scale x),
          |taoLiouvillePairSplitConditionalEntropyError
            x omega a epsilon (a.val * (k + 1)) (k + 1)|)
        atTop (nhds 0) ∧
      Tendsto (fun x =>
        ∑ target,
          |taoLiouvillePairShiftedJointDistribution
              x omega a epsilon (a.val * (scale x + 1)) (scale x + 1) target -
            taoLiouvillePairJointDistribution
              x omega a epsilon (a.val * (scale x + 1)) target|)
        atTop (nhds 0) := by
  obtain ⟨scale, hscale, hblock, hcap, herror⟩ :=
    exists_growing_tao_sublog_scale_with_vanishing_cumulative_translation_error
      omega homega_atTop homega_lower homega_upper a epsilon
  have hfit := eventually_sqrt_capped_shift_fits_logWindow
    omega homega_atTop homega_upper scale hcap
  have hl1 := tendsto_taoLiouvillePairShiftedJointDistribution_l1_of_sqrt_capped_scale
    omega homega_atTop homega_lower homega_upper a epsilon
    (fun x => a.val * (scale x + 1)) scale hcap hfit
  exact ⟨scale, hscale, hblock, hcap, herror, hl1⟩

end

end InfoGeometry.Arithmetic.TaoEntropyFinite
