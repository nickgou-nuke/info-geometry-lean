/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.FiniteParseForest
import InfoGeometry.LLM.SemanticDensity
import InfoGeometry.QuantumContext.CorpusGNS
import InfoGeometry.QuantumContext.GrammarAttention

/-!
# A finite grammar, attention and operator semantics

One positive-evidence selection of parses defines a distribution. A basis
measurement, a GNS projection and a reduced feature operator all recover
the same event mass. The feature vectors are supplied by the model.
-/

noncomputable section

namespace InfoGeometry.LLM.GrammarOperatorBridge

open Matrix Convexity FiniteParseForest SemanticDensity
open InfoGeometry.QuantumContext

section Composition

variable {Noun Sentence : Type*} [Fintype Noun]

/-- Coordinate contraction of a transitive verb. The subject and object
are distinguished arguments, with no symmetry assumed of the verb. -/
def contract (T : Sentence → Matrix Noun Noun ℝ) :
    (Noun → ℝ) →ₗ[ℝ] (Noun → ℝ) →ₗ[ℝ] (Sentence → ℝ) where
  toFun u := {
    toFun := fun v s => u ⬝ᵥ (T s *ᵥ v)
    map_add' := by
      intro v w
      funext s
      exact (congrArg (dotProduct u) (mulVec_add (T s) v w)).trans (dotProduct_add _ _ _)
    map_smul' := by
      intro a v
      funext s
      change u ⬝ᵥ (T s *ᵥ (a • v)) = a • (u ⬝ᵥ (T s *ᵥ v))
      rw [mulVec_smul, dotProduct_smul] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    funext s
    exact add_dotProduct _ _ _
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro v
    funext s
    exact smul_dotProduct a u (T s *ᵥ v)

theorem contract_basis [DecidableEq Noun] (T : Sentence → Matrix Noun Noun ℝ)
    (i j : Noun) (s : Sentence) :
    contract T (Pi.single i 1) (Pi.single j 1) s = T s i j := by
  change Pi.single i (1 : ℝ) ⬝ᵥ (T s *ᵥ Pi.single j 1) = _
  rw [mulVec_single_one, single_one_dotProduct]
  rfl

end Composition

variable {D : Type*} [Fintype D]

section Forest

variable {N V : Type*} [Fintype N] [Fintype V] {g : Grammar N V}
  {a : N} {sentence : List V} (f : g.Forest a sentence D)

/-- Conditional distribution on the selected forest, tilted by an external score. -/
def posterior (s : D → ℝ) : StdSimplex ℝ D :=
  GrammarAttention.tilt (fun d => g.weight (f.parse d)) s
    (fun d => g.weight_nonneg (f.parse d)) f.evidence

theorem unscored (d : D) :
    (posterior f 0).weights d = g.weight (f.parse d) / ∑ e, g.weight (f.parse e) := by
  rw [posterior, GrammarAttention.tilt_zero]

theorem forbidden_iff (s : D → ℝ) (d : D) :
    (posterior f s).weights d = 0 ↔ g.weight (f.parse d) = 0 := by
  rw [posterior, GrammarAttention.tilt_support]

theorem parse_born [DecidableEq D] (s : D → ℝ) (d : D) :
    (inner ℝ (EuclideanSpace.single d 1) (GrammarAttention.ket (posterior f s))) ^ 2 =
      g.weight (f.parse d) * Real.exp (s d) /
        ∑ e, g.weight (f.parse e) * Real.exp (s e) := by
  rw [GrammarAttention.ruleBorn, posterior, GrammarAttention.tilt_weights]
  rfl

/-- Read composed sentence vectors from alternative ordered parses. -/
theorem sentence_readout [DecidableEq D] {I S : Type*} [Fintype I]
    (s : D → ℝ) (T : D → S → Matrix I I ℝ) (u v : D → I → ℝ) (k : S) :
    GrammarAttention.ruleReadout (posterior f s) (fun d => contract (T d) (u d) (v d)) k =
      ∑ d, (posterior f s).weights d * (u d ⬝ᵥ (T d k *ᵥ v d)) := by
  rw [GrammarAttention.ruleReadout_eq, Finset.sum_apply]
  rfl

end Forest

variable [DecidableEq D] {L W : Type*} [DecidableEq L] [Fintype W]

/-- All three measurements refer to the same set of labelled alternatives.
The feature columns are unit vectors, but may coincide. -/
theorem event_agreement (p : StdSimplex ℝ D) (obs : D → L) (a : L)
    (U : Matrix W D ℝ) (hu : ∀ d, ∑ i, U i d ^ 2 = 1) :
    let ρ := density p.weights U (Finset.univ.filter fun d => obs d = a)
    trace ρ = ‖CorpusGNS.ket p.weights (CorpusGNS.wordProjector obs a)‖ ^ 2 ∧
    trace ρ = GrammarAttention.ruleReadout p (fun d => if obs d = a then (1 : ℝ) else 0) := by
  dsimp only
  rw [trace_mass _ (fun d => p.nonneg d) _ hu, CorpusGNS.word_mass _ (fun d => p.nonneg d),
    GrammarAttention.ruleReadout_eq]
  simp [smul_eq_mul, mul_ite]

end InfoGeometry.LLM.GrammarOperatorBridge
