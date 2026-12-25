/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.ParseAlignment
import InfoGeometry.LLM.CyclicAlignment
import InfoGeometry.LLM.WordGNS
import InfoGeometry.LLM.ParseSemantics
import InfoGeometry.LLM.GrammarAttention
import InfoGeometry.LLM.AlignmentLogPartitionFisher

/-!
# One posterior for alignment, semantic density and GNS measurement

Reconstructed on 2026-12-15. The event space is the selected derivation
space. Each edge of a supplied permutation readout selects an event;
its feature density, GNS projection and attention indicator use exactly
the same posterior. Feature columns need not be orthogonal or distinct.
The operator identities retain arbitrary real feature matrices.
-/

noncomputable section

namespace InfoGeometry.LLM.BalancedParseGNS

open Matrix Convexity
open InfoGeometry.QuantumContext

variable {D n W : Type*} [Fintype D] [DecidableEq D]
  [Fintype n] [DecidableEq n] [Fintype W]

/-- Positive feature operator conditioned on an alignment edge, before normalization. -/
def edgeDensity (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (i j : n) : Matrix W W ℝ :=
  ParseSemantics.eventDensity p.weights U (ParseAlignment.edgeEvent align i j)

/-- The edge projection acts on the full real matrix-algebra GNS space. -/
def edgeKet (p : StdSimplex ℝ D) (align : D → Equiv.Perm n) (i j : n) :
    CorpusGNS.Space p.weights :=
  WordGNS.eventKet p.weights (ParseAlignment.edgeEvent align i j)

/-- The centered GNS vector for an edge event under the same parse posterior. -/
def centeredEdgeKet (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (i j : n) : CorpusGNS.Space p.weights :=
  WordGNS.centeredEventKet p (ParseAlignment.edgeEvent align i j)

/-- The centered diagonal GNS observable associated with a matrix of edge
scores. This packages all edge events into the actual finite score function. -/
def centeredAlignmentScoreKet (p : StdSimplex ℝ D)
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) : CorpusGNS.Space p.weights :=
  WordGNS.centeredObservableKet p
    (InfoGeometry.BalancedAttention.alignmentScoreDirection align H)

/-- The mixed Fisher covariance of two matrix score directions is the GNS Gram
pairing of their centered diagonal score observables. -/
theorem alignmentScore_covariance_eq_centeredGNS_gram
    [Nonempty D] (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) (align : D → Equiv.Perm n)
    (H K : Matrix n n ℝ) :
    InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.cov
        (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s)
        (InfoGeometry.BalancedAttention.alignmentScoreDirection align H)
        (InfoGeometry.BalancedAttention.alignmentScoreDirection align K) =
      inner ℝ
        (centeredAlignmentScoreKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align H)
        (centeredAlignmentScoreKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align K) := by
  let p := InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase
  have hmean (f : D → ℝ) :
      InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect
          (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s) f =
        WordGNS.observableMean p f := by
    simp [InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect,
      WordGNS.observableMean, p,
      InfoGeometry.BalancedAttention.gibbsPosteriorSimplex_weights]
  unfold InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.cov
  rw [hmean (fun d =>
      InfoGeometry.BalancedAttention.alignmentScoreDirection align H d *
        InfoGeometry.BalancedAttention.alignmentScoreDirection align K d),
    hmean (InfoGeometry.BalancedAttention.alignmentScoreDirection align H),
    hmean (InfoGeometry.BalancedAttention.alignmentScoreDirection align K)]
  dsimp only [centeredAlignmentScoreKet]
  rw [WordGNS.centeredObservable_inner]
  simp only [p, WordGNS.observableMean]

/-- A matrix score direction has zero GNS Fisher norm exactly when its induced
parse score is constant on the positive-base support. Thus forbidden parses
do not introduce artificial identifiability constraints. -/
theorem alignmentScore_fisher_nullspace_on_support
    [Nonempty D] (b s : D → ℝ)
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) :
    inner ℝ
        (centeredAlignmentScoreKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align H)
        (centeredAlignmentScoreKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align H) = 0 ↔
      ∀ d, 0 < b d →
        InfoGeometry.BalancedAttention.alignmentScoreDirection align H d =
          InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect
            (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s)
            (InfoGeometry.BalancedAttention.alignmentScoreDirection align H) := by
  rw [← alignmentScore_covariance_eq_centeredGNS_gram
    b s hb hbase align H H]
  exact
    InfoGeometry.BalancedAttention.gibbsCov_self_eq_zero_iff_constant_on_support
      hb hbase (InfoGeometry.BalancedAttention.alignmentScoreDirection align H)

/-- The derivative of a matrix-paired alignment coupling in direction `K` is
the GNS Gram pairing of the centered score observables for `H` and `K`. -/
theorem hasDerivAt_alignmentCoupling_pairing_centeredGNS_gram
    [Nonempty D] (b s : D → ℝ)
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (H K : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ => ∑ i : n, ∑ j : n,
        H i j * ParseAlignment.coupling
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b
            (fun d => s d + t *
              InfoGeometry.BalancedAttention.alignmentScoreDirection align K d)
            hb hbase) align i j)
      (inner ℝ
        (centeredAlignmentScoreKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align H)
        (centeredAlignmentScoreKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align K)) 0 := by
  have hcov :=
    InfoGeometry.BalancedAttention.hasDerivAt_alignmentCoupling_pairing_mixed
      (b := b) (s := s) hb hbase align H K
  exact hcov.congr_deriv
    (alignmentScore_covariance_eq_centeredGNS_gram
      b s hb hbase align H K)

omit [Fintype n] in
/-- The Fisher covariance between two alignment-edge indicators is the Gram
pairing of their centered event vectors in the real grammar GNS space. This
joins the finite log-partition geometry to the existing event projection
representation without changing the posterior or its support. -/
theorem alignmentEdge_covariance_eq_centeredGNS_gram
    [Nonempty D] (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) (align : D → Equiv.Perm n)
    (i j k l : n) :
    InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.cov
        (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s)
        (InfoGeometry.BalancedAttention.alignmentEdgeFeature align i j)
        (InfoGeometry.BalancedAttention.alignmentEdgeFeature align k l) =
      inner ℝ
        (centeredEdgeKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align i j)
        (centeredEdgeKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align k l) := by
  let p := InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase
  have hprod :
      InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect
          (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s)
          (fun d =>
            InfoGeometry.BalancedAttention.alignmentEdgeFeature align i j d *
              InfoGeometry.BalancedAttention.alignmentEdgeFeature align k l d) =
        FiniteParse.eventMass p.weights
          (ParseAlignment.edgeEvent align i j ∩ ParseAlignment.edgeEvent align k l) := by
    classical
    simp only [p, InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect,
      InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb,
      InfoGeometry.BalancedAttention.gibbsPosteriorSimplex_weights,
      InfoGeometry.BalancedAttention.alignmentEdgeFeature,
      FiniteParse.eventMass, ParseAlignment.edgeEvent,
      Finset.mem_filter, Finset.mem_univ, Finset.mem_inter, true_and]
    apply Finset.sum_congr rfl
    intro d hd
    by_cases hij : align d i = j <;> by_cases hkl : align d k = l <;>
      simp [hij, hkl]
  have hexp_ij :
      InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect
          (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s)
          (InfoGeometry.BalancedAttention.alignmentEdgeFeature align i j) =
        FiniteParse.eventMass p.weights (ParseAlignment.edgeEvent align i j) := by
    calc
      _ = ParseAlignment.coupling p align i j :=
        InfoGeometry.BalancedAttention.expect_alignmentEdgeFeature_eq_coupling
          hb hbase align i j
      _ = FiniteParse.eventMass p.weights (ParseAlignment.edgeEvent align i j) :=
        ParseAlignment.coupling_entry p align i j
  have hexp_kl :
      InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.expect
          (InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.gibbsProb b s)
          (InfoGeometry.BalancedAttention.alignmentEdgeFeature align k l) =
        FiniteParse.eventMass p.weights (ParseAlignment.edgeEvent align k l) := by
    calc
      _ = ParseAlignment.coupling p align k l :=
        InfoGeometry.BalancedAttention.expect_alignmentEdgeFeature_eq_coupling
          hb hbase align k l
      _ = FiniteParse.eventMass p.weights (ParseAlignment.edgeEvent align k l) :=
        ParseAlignment.coupling_entry p align k l
  rw [InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.cov,
    hprod, hexp_ij, hexp_kl]
  exact (WordGNS.centeredEvent_inner p _ _).symm

omit [Fintype n] in
/-- The derivative of an alignment-coupling entry along an edge-score
perturbation is exactly the GNS Gram pairing of the two centered edge events.
This is the direct Hessian-to-representation closure for the finite parse law. -/
theorem hasDerivAt_alignmentCoupling_centeredGNS_gram
    [Nonempty D] (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d)
    (hbase : 0 < ∑ d, b d) (align : D → Equiv.Perm n)
    (i j k l : n) :
    HasDerivAt
      (fun t : ℝ => ParseAlignment.coupling
        (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b
          (fun d => s d + t *
            InfoGeometry.BalancedAttention.alignmentEdgeFeature align k l d)
          hb hbase) align i j)
      (inner ℝ
        (centeredEdgeKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align i j)
        (centeredEdgeKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align k l)) 0 := by
  have hcov :=
    InfoGeometry.BalancedAttention.hasDerivAt_alignmentCoupling_covariance
      (b := b) (s := s) hb hbase align i j k l
  exact hcov.congr_deriv
    (alignmentEdge_covariance_eq_centeredGNS_gram
      b s hb hbase align i j k l)

omit [Fintype n] in
/-- All three measurements equal the same parse alignment probability. -/
theorem edge_measurements (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ a, U a d ^ 2 = 1) (i j : n) :
    trace (edgeDensity p align U i j) = ParseAlignment.coupling p align i j ∧
      ‖edgeKet p align i j‖ ^ 2 = ParseAlignment.coupling p align i j ∧
      InfoGeometry.QuantumContext.GrammarAttention.ruleReadout p
        (fun d => if d ∈ ParseAlignment.edgeEvent align i j then (1 : ℝ) else 0) =
        ParseAlignment.coupling p align i j := by
  simp only [ParseAlignment.coupling_entry]
  refine ⟨?_, ?_, ?_⟩
  · exact ParseSemantics.trace_eventDensity p.weights p.nonneg U hu _
  · exact WordGNS.eventKet_norm_sq p.weights p.nonneg _
  · exact GrammarAttention.event_readout p _

/-- The directional log-partition derivative is the matrix pairing of edge
scores with feature-density traces. Unit feature columns identify each trace
with the corresponding parse-edge mass. -/
theorem alignment_gradient_density_trace [Nonempty D]
    (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (U : Matrix W D ℝ)
    (hu : ∀ d, ∑ a, U a d ^ 2 = 1) (H : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ => InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.logPartition b
        (fun d => s d + t *
          InfoGeometry.BalancedAttention.alignmentScoreDirection align H d))
      (∑ i : n, ∑ j : n,
        H i j * Matrix.trace (edgeDensity
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align U i j)) 0 := by
  let p := InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase
  have hgradient :=
    InfoGeometry.BalancedAttention.hasDerivAt_alignmentLogPartition_matrixDirection
      (b := b) (s := s) hb hbase align H
  apply hgradient.congr_deriv
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact congrArg (fun x : ℝ => H i j * x)
    (edge_measurements p align U hu i j).1.symm

/-- The directional log-partition derivative is also the pairing of edge
scores with squared norms of the actual event vectors in the real GNS quotient.
This norm identity needs no feature-map normalization. -/
theorem alignment_gradient_eventKet_norm [Nonempty D]
    (b s : D → ℝ) (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d)
    (align : D → Equiv.Perm n) (H : Matrix n n ℝ) :
    HasDerivAt
      (fun t : ℝ => InfoGeometry.QuantumContext.AlignmentLogPartitionFisher.logPartition b
        (fun d => s d + t *
          InfoGeometry.BalancedAttention.alignmentScoreDirection align H d))
      (∑ i : n, ∑ j : n,
        H i j * ‖edgeKet
          (InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase)
          align i j‖ ^ 2) 0 := by
  let p := InfoGeometry.BalancedAttention.gibbsPosteriorSimplex b s hb hbase
  have hgradient :=
    InfoGeometry.BalancedAttention.hasDerivAt_alignmentLogPartition_matrixDirection
      (b := b) (s := s) hb hbase align H
  apply hgradient.congr_deriv
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hket : ‖edgeKet p align i j‖ ^ 2 = ParseAlignment.coupling p align i j := by
    change ‖WordGNS.eventKet p.weights (ParseAlignment.edgeEvent align i j)‖ ^ 2 = _
    rw [WordGNS.eventKet_norm_sq p.weights p.nonneg]
    exact (ParseAlignment.coupling_entry p align i j).symm
  exact congrArg (fun x : ℝ => H i j * x)
    hket.symm

omit [Fintype n] in
theorem edge_positive (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (i j : n) : (edgeDensity p align U i j).PosSemidef :=
  SemanticDensity.positive p.weights U _

omit [Fintype W] in
/-- Summing all destinations reconstructs the whole feature operator.
This matrix equality does not assume unit feature columns. -/
theorem row_operator_sum (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (i : n) :
    (∑ j, edgeDensity p align U i j) =
      ParseSemantics.eventDensity p.weights U Finset.univ := by
  ext a b
  simp only [Matrix.sum_apply, edgeDensity, ParseSemantics.eventDensity,
    SemanticDensity.density_apply p.weights p.nonneg]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [ParseAlignment.edgeEvent, eq_comm]

theorem row_trace (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ a, U a d ^ 2 = 1) (i : n) :
    (∑ j, trace (edgeDensity p align U i j)) = 1 := by
  have he (j : n) := (edge_measurements p align U hu i j).1
  simp only [he]
  exact ParseAlignment.row_mass p align i

theorem column_trace (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ a, U a d ^ 2 = 1) (j : n) :
    (∑ i, trace (edgeDensity p align U i j)) = 1 := by
  have he (i : n) := (edge_measurements p align U hu i j).1
  simp only [he]
  exact ParseAlignment.column_mass p align j

omit [Fintype n] in
/-- Positive edge evidence certifies the inverse used in conditional normalization. -/
theorem conditional_edge (p : StdSimplex ℝ D) (align : D → Equiv.Perm n)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ a, U a d ^ 2 = 1) (i j : n)
    (hp : 0 < ParseAlignment.coupling p align i j) :
    let X := (ParseAlignment.coupling p align i j)⁻¹ • edgeDensity p align U i j
    X.PosSemidef ∧ trace X = 1 := by
  have ht := (edge_measurements p align U hu i j).1
  have htrace : 0 < trace (edgeDensity p align U i j) := by rwa [ht]
  have hc := SemanticDensity.conditional p.weights U (ParseAlignment.edgeEvent align i j) htrace
  change let X := (trace (edgeDensity p align U i j))⁻¹ • edgeDensity p align U i j
    X.PosSemidef ∧ trace X = 1 at hc
  simpa only [ht] using hc

section Forest

open FiniteParseForest

variable {N V : Type*} [Fintype N] [Fintype V] {g : Grammar N V}
  {a : N} {sentence : List V}

/-- Typed grammar conditioning, balanced readout and operator measurements
compose without changing the forest's posterior. -/
theorem forest_reconstruction (f : g.Forest a sentence D) (score : D → ℝ)
    (align : D → Equiv.Perm n) (U : Matrix W D ℝ) (hu : ∀ d, ∑ k, U k d ^ 2 = 1) :
    let p := FiniteParse.posterior f score
    ParseAlignment.coupling p align ∈ doublyStochastic ℝ n ∧
      ∀ i j, trace (edgeDensity p align U i j) = ParseAlignment.coupling p align i j ∧
        ‖edgeKet p align i j‖ ^ 2 = ParseAlignment.coupling p align i j := by
  dsimp only
  refine ⟨ParseAlignment.coupling_bistochastic _ align, ?_⟩
  intro i j
  have h := edge_measurements (FiniteParse.posterior f score) align U hu i j
  exact ⟨h.1, h.2.1⟩

end Forest

/-- Density measurements do not evade the cyclic alignment obstruction. -/
theorem cyclic_density_obstruction (U : Matrix W (Fin 3) ℝ)
    (hu : ∀ d, ∑ a, U a d ^ 2 = 1) :
    ¬ ∃ p : StdSimplex ℝ (Fin 3), ∀ i j,
      trace (edgeDensity p InfoGeometry.BalancedAttention.cyclicShift U i j) =
        InfoGeometry.BalancedAttention.cyclicMaskWitness i j := by
  rintro ⟨p, hp⟩
  apply InfoGeometry.BalancedAttention.cyclicMaskWitness_not_mem
  have hEq : ParseAlignment.coupling p InfoGeometry.BalancedAttention.cyclicShift =
      InfoGeometry.BalancedAttention.cyclicMaskWitness := by
    ext i j
    exact (edge_measurements p InfoGeometry.BalancedAttention.cyclicShift U hu i j).1.symm.trans
      (hp i j)
  rw [← hEq]
  exact ParseAlignment.coupling_mem_alignmentHull p InfoGeometry.BalancedAttention.cyclicShift

end InfoGeometry.LLM.BalancedParseGNS
