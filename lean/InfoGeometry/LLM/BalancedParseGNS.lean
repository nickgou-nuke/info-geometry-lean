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
