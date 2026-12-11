/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.ProjectiveExponentialAffineBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# From a finite grammar prior to an attention readout

The prior may vanish on forbidden productions. A score changes its relative
weights on the same support. Each normalized law has a nonnegative square-root
representative in the real Euclidean space indexed by choices. The basis
bras in that space differ from keys in the feature space.
-/

noncomputable section

namespace InfoGeometry.QuantumContext.GrammarAttention

open Convexity
open InfoGeometry.Geometry.ProjectiveExponentialAffineBridge

variable {ι d : Type*} {E : Type*}

/-- Real amplitudes in the distinguished basis of alternatives. -/
def ket (P : StdSimplex ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => Real.sqrt (P.weights i)

variable [Fintype ι]

theorem ket_norm_sq (P : StdSimplex ℝ ι) : ‖ket P‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← P.total_of_fintype]
  exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (P.nonneg i)

/-- Total unnormalized mass after applying the score. -/
def partition (p s : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.exp (s i)

theorem partition_pos (p s : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h : 0 < ∑ i, p i) :
    0 < partition p s := by
  obtain ⟨j, hj, hjp⟩ :=
    (Finset.sum_pos_iff_of_nonneg (f := p) (s := Finset.univ) (fun i _ => hp i)).mp h
  unfold partition
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hp i) (Real.exp_pos (s i)).le)
    ⟨j, hj, mul_pos hjp (Real.exp_pos (s j))⟩

/-- An exponentially tilted finite law. Only the total prior mass must be positive. -/
def tilt (p s : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h : 0 < ∑ i, p i) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm fun i => p i * Real.exp (s i) / partition p s
  nonneg i := by
    simpa using div_nonneg (mul_nonneg (hp i) (Real.exp_pos (s i)).le)
      (partition_pos p s hp h).le
  total := by
    have ht : (∑ i, p i * Real.exp (s i) / partition p s) = 1 := by
      rw [← Finset.sum_div]
      exact div_self (partition_pos p s hp h).ne'
    simpa [Finsupp.sum_fintype] using ht

theorem tilt_weights (p s : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h : 0 < ∑ i, p i) (i : ι) :
    (tilt p s hp h).weights i = p i * Real.exp (s i) / partition p s := by
  simp [tilt]

theorem tilt_support (p s : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h : 0 < ∑ i, p i) (i : ι) :
    (tilt p s hp h).weights i = 0 ↔ p i = 0 := by
  rw [tilt_weights, div_eq_zero_iff, mul_eq_zero]
  simp only [(Real.exp_pos (s i)).ne', (partition_pos p s hp h).ne', or_false]

theorem tilt_zero (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (h : 0 < ∑ i, p i) (i : ι) :
    (tilt p 0 hp h).weights i = p i / ∑ j, p j := by
  simp only [tilt_weights, partition, Pi.zero_apply, Real.exp_zero, mul_one]

section Measurement

variable [DecidableEq ι]

theorem ruleAmplitude (P : StdSimplex ℝ ι) (i : ι) :
    inner ℝ (EuclideanSpace.single i 1) (ket P) = Real.sqrt (P.weights i) := by
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, ket]

theorem ruleBorn (P : StdSimplex ℝ ι) (i : ι) :
    (inner ℝ (EuclideanSpace.single i 1) (ket P)) ^ 2 = P.weights i := by
  rw [ruleAmplitude]
  exact Real.sq_sqrt (P.nonneg i)

/-- Coherent addition gives a cross term. The superposition is not assumed normalized. -/
theorem twoParseInterference (P Q : StdSimplex ℝ ι) (a b : ℝ) (i : ι) :
    (inner ℝ (EuclideanSpace.single i 1) (a • ket P + b • ket Q)) ^ 2 =
      a ^ 2 * P.weights i + b ^ 2 * Q.weights i +
        2 * (a * Real.sqrt (P.weights i)) * (b * Real.sqrt (Q.weights i)) := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, add_sq',
    mul_pow, mul_pow, ruleBorn, ruleBorn, ruleAmplitude, ruleAmplitude]

variable [AddCommMonoid E] [Module ℝ E]

/-- Read a vector at the measured alternative and take its expectation. -/
def ruleReadout (P : StdSimplex ℝ ι) (V : ι → E) : E :=
  ∑ i, (inner ℝ (EuclideanSpace.single i 1) (ket P)) ^ 2 • V i

theorem ruleReadout_eq (P : StdSimplex ℝ ι) (V : ι → E) :
    ruleReadout P V = ∑ i, P.weights i • V i := by
  simp only [ruleReadout, ruleBorn]

end Measurement

/-- Keys and queries live in feature space, with an explicit inverse temperature. -/
def scores [Fintype d] (β : ℝ) (q : EuclideanSpace ℝ d) (K : ι → EuclideanSpace ℝ d) :
    ι → ℝ := fun i => β * inner ℝ (K i) q

section Attention

variable {n : ℕ}

theorem flat_mass : 0 < ∑ _ : Fin (n + 1), (1 : ℝ) :=
  Finset.sum_pos (fun _ _ => zero_lt_one) Finset.univ_nonempty

/-- Equal prior weights recover the repository's projective softmax. -/
theorem flat_tilt (s : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (tilt (fun _ => 1) s (fun _ => zero_le_one) flat_mass).weights i = softmax s i := by
  rw [tilt_weights]
  simp only [partition, one_mul, div_eq_mul_inv]
  exact mul_comm _ _

theorem qkvReadout [Fintype d] [AddCommMonoid E] [Module ℝ E]
    (β : ℝ) (q : EuclideanSpace ℝ d) (K : Fin (n + 1) → EuclideanSpace ℝ d)
    (V : Fin (n + 1) → E) :
    ruleReadout (tilt (fun _ => 1) (scores β q K) (fun _ => zero_le_one) flat_mass) V =
      ∑ i, softmax (scores β q K) i • V i := by
  simp only [ruleReadout_eq, flat_tilt]

/-- A zero query gives zero raw overlaps while every unmasked softmax weight is positive. -/
theorem rawScore_sq_ne_attention_of_zero_query [Fintype d] (β : ℝ)
    (K : Fin (n + 1) → EuclideanSpace ℝ d) (i : Fin (n + 1)) :
    (scores β 0 K i) ^ 2 ≠ softmax (scores β 0 K) i := by
  have hz : scores β 0 K i = 0 := by rw [scores, inner_zero_right, mul_zero]
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact (simplexNormalize_pos (expMap (scores β 0 K)) i).ne

end Attention
end InfoGeometry.QuantumContext.GrammarAttention
