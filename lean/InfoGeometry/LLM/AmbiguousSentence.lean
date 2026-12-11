/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.GrammarOperatorBridge

/-!
# Two bracketings of the same three-terminal sentence

The grammar has one nonterminal and two equiprobable productions, "emit x"
and "split into two children". The trees differ in structure alone. Scoring
the two choices equally yields equal conditional probabilities. The choice
of a semantic feature for each parse is additional data.
-/

noncomputable section

namespace InfoGeometry.LLM.AmbiguousSentence

open GrammarOperatorBridge SemanticDensity
open InfoGeometry.QuantumContext

theorem balanced (d : Bool) : (posterior forest 0).weights d = 1 / 2 := by
  rw [unscored]
  norm_num [forest, Fintype.sum_bool, tree_weight]

theorem born_balanced (d : Bool) :
    (inner ℝ (EuclideanSpace.single d 1) (GrammarAttention.ket (posterior forest 0))) ^ 2 =
      1 / 2 := by
  rw [GrammarAttention.ruleBorn, balanced]

/-- Keeping the parse labels as orthogonal features yields a mixed density. -/
theorem orthogonal_meanings :
    density (posterior forest 0).weights (1 : Matrix Bool Bool ℝ) Finset.univ =
      (1 / 2 : ℝ) • (1 : Matrix Bool Bool ℝ) := by
  apply Matrix.ext
  intro i j
  rw [density_apply _ (fun d => (posterior forest 0).nonneg d)]
  cases i <;> cases j <;> norm_num [Fintype.sum_bool, balanced, Matrix.one_apply]

/-- Both parses select the same basis vector in the same feature space. -/
theorem coincident_meanings :
    density (posterior forest 0).weights
      (Matrix.of fun i : Bool => fun _ : Bool => if i then (0 : ℝ) else 1) Finset.univ =
      Matrix.diagonal (fun i : Bool => if i then (0 : ℝ) else 1) := by
  apply Matrix.ext
  intro i j
  rw [density_apply _ (fun d => (posterior forest 0).nonneg d)]
  cases i <;> cases j <;> norm_num [Fintype.sum_bool, balanced, Matrix.diagonal_apply]

end InfoGeometry.LLM.AmbiguousSentence
