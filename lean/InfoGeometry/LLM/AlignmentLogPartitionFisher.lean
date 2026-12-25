/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.LLM.AlignmentPolytope
import InfoGeometry.LLM.ParseAlignment
import InfoGeometry.QuantumContext.AlignmentLogPartitionFisher

/-!
# Log-Partition Derivatives for Restricted Alignment Readouts

For a finite derivation type `D` and a supplied map from derivations to
permutations, the indicator of an edge `(i,j)` is a feature on derivations.
This module specializes the finite Gibbs log-partition derivative to those
features: its first derivative is the expected edge occupancy, and its mixed
second derivative is the covariance of two edge occupancies.
For a matrix-valued edge-score direction, the derivative is the matrix pairing
of that direction with the parse-alignment coupling. For strictly positive base
weights, the same native grammar posterior attains the Gibbs variational
maximum of expected score minus relative entropy. The derivative of the full
coupling pairing along any matrix direction is its Gibbs variance, hence
nonnegative.

The statements concern the finite derivation family and its supplied alignment
map. They do not assert that every grammar has a finite derivation type or that
the restricted alignment hull equals the full Birkhoff polytope.
-/

namespace InfoGeometry.BalancedAttention

open Convexity
open InfoGeometry.QuantumContext.AlignmentLogPartitionFisher

variable {D n : Type*} [Fintype D] [Nonempty D]

/-- Package a nonnegative finite Gibbs law with positive total base mass as the
native posterior simplex used by parse-alignment couplings. Zero-weight
derivations remain zero-weight in the tilted posterior. -/
noncomputable def gibbsPosteriorSimplex (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) :
    StdSimplex ℝ D where
  weights := Finsupp.equivFunOnFinite.symm (gibbsProb b s)
  nonneg d := by
    exact gibbsProb_nonneg_of_nonneg_total hb hbase s d
  total := by
    simpa [Finsupp.sum_fintype] using sum_gibbsProb_of_nonneg_total hb hbase s

@[simp] theorem gibbsPosteriorSimplex_weights [DecidableEq D]
    (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (d : D) :
    (gibbsPosteriorSimplex b s hb hbase).weights d = gibbsProb b s d := by
  simp [gibbsPosteriorSimplex]

/-- Exponential score tilting does not create support on a zero-weight parse. -/
theorem gibbsPosteriorSimplex_support [DecidableEq D]
    (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (d : D) :
    (gibbsPosteriorSimplex b s hb hbase).weights d = 0 ↔ b d = 0 := by
  rw [gibbsPosteriorSimplex_weights]
  exact gibbsProb_eq_zero_iff_base_eq_zero hb hbase s d

/-- The finite Gibbs simplex is the repository's existing grammar tilt
construction for the same base weights and score. -/
theorem gibbsPosteriorSimplex_eq_grammarTilt [DecidableEq D]
    (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) :
    gibbsPosteriorSimplex b s hb hbase =
      InfoGeometry.QuantumContext.GrammarAttention.tilt b s hb hbase := by
  apply StdSimplex.ext
  ext d
  rw [gibbsPosteriorSimplex_weights,
    InfoGeometry.QuantumContext.GrammarAttention.tilt_weights]
  rfl

/-- Every full-support grammar posterior has variational score at most the
log-partition value. This specializes the Gibbs variational inequality to the
repository's native simplex representation. -/
theorem gibbsPosteriorSimplex_variational_upper_bound [DecidableEq D]
    {b s : D → ℝ} (hb : ∀ d, 0 < b d)
    (q : StdSimplex ℝ D) (hq : ∀ d, 0 < q.weights d) :
    expect q.weights s - klDiv q.weights b ≤ logPartition b s := by
  exact gibbs_variational_le hb hq q.total_of_fintype s

/-- The repository's grammar posterior attains the Gibbs variational value. -/
theorem gibbsPosteriorSimplex_variational_eq [DecidableEq D]
    (b s : D → ℝ) (hb : ∀ d, 0 < b d) :
    expect (gibbsPosteriorSimplex b s (fun d => (hb d).le)
      (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights s -
      klDiv (gibbsPosteriorSimplex b s (fun d => (hb d).le)
        (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights b =
      logPartition b s := by
  have hweights : (gibbsPosteriorSimplex b s (fun d => (hb d).le)
      (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights = gibbsProb b s := by
    funext d
    exact gibbsPosteriorSimplex_weights b s (fun d => (hb d).le)
      (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty) d
  rw [hweights]
  exact gibbs_variational_eq_tilted hb s

/-- Among full-support probability vectors on the finite derivation type, the
Gibbs grammar posterior maximizes expected score minus relative entropy to its
base weights. This is the finite variational characterization of the same
posterior used by the alignment coupling. -/
theorem gibbsPosteriorSimplex_variational_optimal [DecidableEq D]
    (b s : D → ℝ) (hb : ∀ d, 0 < b d)
    (q : StdSimplex ℝ D) (hq : ∀ d, 0 < q.weights d) :
    expect q.weights s - klDiv q.weights b ≤
      expect (gibbsPosteriorSimplex b s (fun d => (hb d).le)
        (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights s -
      klDiv (gibbsPosteriorSimplex b s (fun d => (hb d).le)
        (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights b := by
  calc
    expect q.weights s - klDiv q.weights b ≤ logPartition b s :=
      gibbsPosteriorSimplex_variational_upper_bound hb q hq
    _ = expect (gibbsPosteriorSimplex b s (fun d => (hb d).le)
          (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights s -
        klDiv (gibbsPosteriorSimplex b s (fun d => (hb d).le)
          (Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty)).weights b :=
      (gibbsPosteriorSimplex_variational_eq b s hb).symm

/-- Indicator feature for whether derivation `d` aligns source position `i`
with target position `j`. -/
noncomputable def alignmentEdgeFeature [DecidableEq n]
    (align : D → Equiv.Perm n) (i j : n) : D → ℝ :=
  fun d => if align d i = j then 1 else 0

/-- The derivative of the grammar log-partition in an edge-indicator direction
is the Gibbs probability assigned to that edge. -/
theorem hasDerivAt_alignmentLogPartition [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (i j : n) :
    HasDerivAt
      (fun t : ℝ => logPartition b
        (fun d => s d + t * alignmentEdgeFeature align i j d))
      (expect (gibbsProb b s) (alignmentEdgeFeature align i j)) 0 := by
  exact hasDerivAt_logPartition_of_nonneg_total hb hbase s
    (alignmentEdgeFeature align i j)

/-- Expected edge-indicator occupancy under the Gibbs law equals the matching
entry of the parse-alignment coupling built from that same law. -/
theorem expect_alignmentEdgeFeature_eq_coupling [DecidableEq D] [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (i j : n) :
    expect (gibbsProb b s) (alignmentEdgeFeature align i j) =
      InfoGeometry.LLM.ParseAlignment.coupling (gibbsPosteriorSimplex b s hb hbase) align i j := by
  rw [InfoGeometry.LLM.ParseAlignment.coupling_entry]
  simp [expect, alignmentEdgeFeature, InfoGeometry.LLM.ParseAlignment.edgeEvent,
    InfoGeometry.LLM.FiniteParse.eventMass, gibbsPosteriorSimplex_weights]

/-- The alignment log-partition derivative is the corresponding entry of the
parse-alignment coupling, not only an abstract expected feature. -/
theorem hasDerivAt_alignmentLogPartition_eq_coupling [DecidableEq D] [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (i j : n) :
    HasDerivAt
      (fun t : ℝ => logPartition b
        (fun d => s d + t * alignmentEdgeFeature align i j d))
      (InfoGeometry.LLM.ParseAlignment.coupling (gibbsPosteriorSimplex b s hb hbase) align i j) 0 := by
  rw [← expect_alignmentEdgeFeature_eq_coupling hb hbase align i j]
  exact hasDerivAt_alignmentLogPartition hb hbase align i j

/-- Score direction induced by a real matrix of edge parameters. Each
derivation receives the sum of the parameters on its aligned edges. -/
noncomputable def alignmentScoreDirection [Fintype n] [DecidableEq n]
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) : D → ℝ :=
  fun d => ∑ i : n, ∑ j : n,
    H i j * alignmentEdgeFeature align i j d

/-- The expected directional alignment score is the matrix pairing of the
edge-parameter direction with the parse-alignment coupling. -/
theorem expect_alignmentScoreDirection_eq_coupling_pairing
    [Fintype n] [DecidableEq n] [DecidableEq D]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) :
    expect (gibbsProb b s) (alignmentScoreDirection align H) =
      ∑ i : n, ∑ j : n,
        H i j * InfoGeometry.LLM.ParseAlignment.coupling
          (gibbsPosteriorSimplex b s hb hbase) align i j := by
  classical
  unfold expect alignmentScoreDirection
  calc
    _ = ∑ d, ∑ i : n, ∑ j : n,
          gibbsProb b s d * (H i j * alignmentEdgeFeature align i j d) := by
      apply Finset.sum_congr rfl
      intro d hd
      simp_rw [Finset.mul_sum]
    _ = ∑ i : n, ∑ j : n, ∑ d,
          gibbsProb b s d * (H i j * alignmentEdgeFeature align i j d) := by
      rw [Finset.sum_comm]
      congr 1
      funext i
      rw [Finset.sum_comm]
    _ = ∑ i : n, ∑ j : n, H i j *
          expect (gibbsProb b s) (alignmentEdgeFeature align i j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      calc
        (∑ d, gibbsProb b s d * (H i j * alignmentEdgeFeature align i j d)) =
            ∑ d, H i j * (gibbsProb b s d * alignmentEdgeFeature align i j d) := by
          apply Finset.sum_congr rfl
          intro d hd
          ring
        _ = H i j * expect (gibbsProb b s) (alignmentEdgeFeature align i j) := by
          rw [expect, ← Finset.mul_sum]
    _ = ∑ i : n, ∑ j : n,
          H i j * InfoGeometry.LLM.ParseAlignment.coupling
            (gibbsPosteriorSimplex b s hb hbase) align i j := by
      simp_rw [expect_alignmentEdgeFeature_eq_coupling hb hbase align]

/-- The directional derivative of the grammar log-partition under a matrix
perturbation of all alignment-edge scores is the coupling matrix pairing with
that perturbation. Thus the entire coupling matrix is the score gradient. -/
theorem hasDerivAt_alignmentLogPartition_matrixDirection
    [Fintype n] [DecidableEq n] [DecidableEq D]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ => logPartition b
        (fun d => s d + t * alignmentScoreDirection align H d))
      (∑ i : n, ∑ j : n,
        H i j * InfoGeometry.LLM.ParseAlignment.coupling
          (gibbsPosteriorSimplex b s hb hbase) align i j) 0 := by
  exact (hasDerivAt_logPartition_of_nonneg_total hb hbase s
    (alignmentScoreDirection align H)).congr_deriv
      (expect_alignmentScoreDirection_eq_coupling_pairing hb hbase align H)

/-- The mixed directional second derivative for two alignment edges is their
Gibbs covariance (the corresponding finite Fisher information entry). -/
theorem hasDerivAt_alignmentEdgeExpectation [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n)
    (i j k l : n) :
    HasDerivAt
      (fun t : ℝ => expect (gibbsProb b
        (fun d => s d + t * alignmentEdgeFeature align k l d))
        (alignmentEdgeFeature align i j))
      (cov (gibbsProb b s)
        (alignmentEdgeFeature align i j) (alignmentEdgeFeature align k l)) 0 := by
  exact hasDerivAt_expect_gibbsProb_of_nonneg_total hb hbase s
    (alignmentEdgeFeature align i j) (alignmentEdgeFeature align k l)

/-- Perturbing one edge score changes another entry of the Gibbs alignment
coupling at the covariance rate of their two edge indicators. -/
theorem hasDerivAt_alignmentCoupling_covariance [DecidableEq D] [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n)
    (i j k l : n) :
    HasDerivAt
      (fun t : ℝ => InfoGeometry.LLM.ParseAlignment.coupling
        (gibbsPosteriorSimplex b
          (fun d => s d + t * alignmentEdgeFeature align k l d) hb hbase) align i j)
      (cov (gibbsProb b s)
        (alignmentEdgeFeature align i j) (alignmentEdgeFeature align k l)) 0 := by
  have hcoupling :
      (fun t : ℝ => InfoGeometry.LLM.ParseAlignment.coupling
        (gibbsPosteriorSimplex b
          (fun d => s d + t * alignmentEdgeFeature align k l d) hb hbase) align i j) =
      fun t => expect (gibbsProb b
        (fun d => s d + t * alignmentEdgeFeature align k l d))
        (alignmentEdgeFeature align i j) := by
    funext t
    exact (expect_alignmentEdgeFeature_eq_coupling hb hbase
      (align := align) (i := i) (j := j)).symm
  rw [hcoupling]
  exact hasDerivAt_alignmentEdgeExpectation hb hbase align i j k l

/-- The diagonal of the alignment Fisher covariance is nonnegative. Equivalently,
the log-partition is convex along every single-edge score direction. -/
theorem alignmentEdge_fisher_nonneg [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (i j : n) :
    0 ≤ cov (gibbsProb b s)
      (alignmentEdgeFeature align i j) (alignmentEdgeFeature align i j) := by
  apply cov_self_nonneg
  · intro d
    exact gibbsProb_nonneg_of_nonneg_total hb hbase s d
  · exact sum_gibbsProb_of_nonneg_total hb hbase s

/-- The derivative of the full alignment-coupling pairing in a matrix score
direction is the Gibbs covariance of that direction with itself. This is the
directional Fisher Hessian of the log-partition, rather than only one of its
edge-coordinate entries. -/
theorem hasDerivAt_alignmentCoupling_pairing [Fintype n] [DecidableEq n]
    [DecidableEq D] {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) (align : D → Equiv.Perm n) (H : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ i : n, ∑ j : n,
        H i j * InfoGeometry.LLM.ParseAlignment.coupling
          (gibbsPosteriorSimplex b
            (fun d => s d + t * alignmentScoreDirection align H d) hb hbase)
          align i j)
      (cov (gibbsProb b s) (alignmentScoreDirection align H)
        (alignmentScoreDirection align H)) 0 := by
  let score := alignmentScoreDirection align H
  have hpairing :
      (fun t : ℝ => ∑ i : n, ∑ j : n,
        H i j * InfoGeometry.LLM.ParseAlignment.coupling
          (gibbsPosteriorSimplex b (fun d => s d + t * score d) hb hbase)
          align i j) =
      fun t => expect (gibbsProb b (fun d => s d + t * score d)) score := by
    funext t
    simpa [score] using
      (expect_alignmentScoreDirection_eq_coupling_pairing
        (b := b) (s := fun d => s d + t * score d) hb hbase align H).symm
  rw [hpairing]
  exact hasDerivAt_expect_gibbsProb_of_nonneg_total hb hbase s score score

/-- The mixed alignment Hessian pairs an observable score direction `H` with
the perturbation direction `K`. Its derivative is the Gibbs covariance of the
two induced derivation scores, so it records cross-direction Fisher response.
-/
theorem hasDerivAt_alignmentCoupling_pairing_mixed [Fintype n] [DecidableEq n]
    [DecidableEq D] {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) (align : D → Equiv.Perm n)
    (H K : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ i : n, ∑ j : n,
        H i j * InfoGeometry.LLM.ParseAlignment.coupling
          (gibbsPosteriorSimplex b
            (fun d => s d + t * alignmentScoreDirection align K d) hb hbase)
          align i j)
      (cov (gibbsProb b s) (alignmentScoreDirection align H)
        (alignmentScoreDirection align K)) 0 := by
  have hpairing :
      (fun t : ℝ => ∑ i : n, ∑ j : n,
        H i j * InfoGeometry.LLM.ParseAlignment.coupling
          (gibbsPosteriorSimplex b
            (fun d => s d + t * alignmentScoreDirection align K d) hb hbase)
          align i j) =
      fun t => expect (gibbsProb b
        (fun d => s d + t * alignmentScoreDirection align K d))
        (alignmentScoreDirection align H) := by
    funext t
    exact (expect_alignmentScoreDirection_eq_coupling_pairing
      (b := b) (s := fun d => s d + t * alignmentScoreDirection align K d)
      hb hbase align H).symm
  rw [hpairing]
  exact hasDerivAt_expect_gibbsProb_of_nonneg_total hb hbase s
    (alignmentScoreDirection align H) (alignmentScoreDirection align K)

/-- The directional Fisher Hessian for every matrix perturbation is
nonnegative, so the alignment log-partition is convex along every such line. -/
theorem alignmentCoupling_fisher_direction_nonneg [Fintype n] [DecidableEq n]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) :
    0 ≤ cov (gibbsProb b s) (alignmentScoreDirection align H)
      (alignmentScoreDirection align H) := by
  apply cov_self_nonneg
  · intro d
    exact gibbsProb_nonneg_of_nonneg_total hb hbase s d
  · exact sum_gibbsProb_of_nonneg_total hb hbase s

/-- The Gibbs Fisher variance vanishes exactly on score functions that are
constant over the positive-base support. Zero-base labels remain in the finite
carrier but cannot create curvature or constrain the score. -/
theorem gibbsCov_self_eq_zero_iff_constant_on_support [Nonempty D]
    {b s : D → ℝ} (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) (v : D → ℝ) :
    cov (gibbsProb b s) v v = 0 ↔
      ∀ d, 0 < b d → v d = expect (gibbsProb b s) v := by
  rw [cov_self_eq_expect_sq_sub
    (p := gibbsProb b s) (v := v)
    (sum_gibbsProb_of_nonneg_total hb hbase s)]
  constructor
  · intro h d hbd
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ =>
      mul_nonneg (gibbsProb_nonneg_of_nonneg_total hb hbase s e)
        (sq_nonneg (v e - expect (gibbsProb b s) v)))).mp h
    have hterm := hterms d (Finset.mem_univ d)
    have hprob_pos : 0 < gibbsProb b s d := by
      unfold gibbsProb
      exact div_pos (mul_pos hbd (Real.exp_pos (s d)))
        (partitionZ_pos_of_nonneg_total hb hbase s)
    have hprob : gibbsProb b s d ≠ 0 := ne_of_gt hprob_pos
    have hsq : (v d - expect (gibbsProb b s) v) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm).resolve_left hprob
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hconst
    apply Finset.sum_eq_zero
    intro d hd
    by_cases hbd : 0 < b d
    · simp [hconst d hbd]
    · have hb0 : b d = 0 := le_antisymm (le_of_not_gt hbd) (hb d)
      have hprob : gibbsProb b s d = 0 :=
        (gibbsProb_eq_zero_iff_base_eq_zero hb hbase s d).2 hb0
      simp [hprob]

end InfoGeometry.BalancedAttention
