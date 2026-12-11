/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

noncomputable section

/-!
# Kernel-checked formalization of the factorial analysis in arXiv:2604.16538v1

"Understanding Tool-Augmented Agents for Lean Formalization: A Factorial Analysis"
(Zhang, Gallardo, Raissi, Murthy, 2026).

The paper is an empirical study and contains no mathematical theorems; what is
formalizable is its **quantitative factorial arithmetic**. We encode the eight
`2^3` configurations `(T, F, S)` of Table 3 as the existing carrier `Fin 8`
(bit layout `index = 4*T + 2*F + S`), the reported Faithful accuracies as a
vector `Y : Fin 8 → ℝ`, and the paper's main-effect (Eq. 1), simple-effect, and
difference-in-differences interaction operators as finite averages. We then prove
the headline numbers of Tables 2–4 as exact kernel-checked equalities, and the
judge-containment cardinality bounds of Section 4.5 as general `Finset` lemmas.

All numeric values are exact binary fractions, so every result closes by `norm_num`.
No `sorry`, no new carriers, no added axioms.
-/

namespace InfoGeometry.Canonical.FactorialLeanFormalization

/-! ## The eight `2^3` configurations and the reported Faithful accuracies (Table 3) -/

/-- Faithful accuracy (%) for each configuration, indexed by `i = 4*T + 2*F + S`.
Order: `000, 001, 010, 011, 100, 101, 110, 111`. -/
def Y : Fin 8 → ℝ := ![19.75, 33, 61.25, 62, 24.5, 36, 58.75, 60.5]

@[simp] lemma Y_0 : Y 0 = 19.75 := by norm_num [Y]
@[simp] lemma Y_1 : Y 1 = 33 := by norm_num [Y]
@[simp] lemma Y_2 : Y 2 = 61.25 := by norm_num [Y]
@[simp] lemma Y_3 : Y 3 = 62 := by norm_num [Y]
@[simp] lemma Y_4 : Y 4 = 24.5 := by norm_num [Y]
@[simp] lemma Y_5 : Y 5 = 36 := by norm_num [Y]
@[simp] lemma Y_6 : Y 6 = 58.75 := by norm_num [Y]
@[simp] lemma Y_7 : Y 7 = 60.5 := by norm_num [Y]

/-- Factor selectors: membership of a configuration in the `X = 1` / `X = 0` level. -/
def selT (i : Fin 8) : Bool := decide (i.val / 4 = 1)
def selF (i : Fin 8) : Bool := decide (i.val / 2 % 2 = 1)
def selS (i : Fin 8) : Bool := decide (i.val % 2 = 1)

/-! ## Main effects (Eq. 1): `Effect(X) = E[Y | X=1] - E[Y | X=0]` -/

/-- Factorial main effect of a factor with selector `sel`, averaging uniformly over
the four configurations at each level. -/
def mainEffect (sel : Fin 8 → Bool) : ℝ :=
  (∑ i, if sel i then Y i else 0) / 4 - (∑ i, if !sel i then Y i else 0) / 4

/-- Feedback is the capability bottleneck: `Effect(F) = +32.3125` (Table 4: `+32.3`). -/
theorem mainEffect_F : mainEffect selF = 32.3125 := by
  simp [mainEffect, selF, Fin.sum_univ_eight]
  norm_num

/-- Search is a stabilizer: `Effect(S) = +6.8125` (Table 4: `+6.8`). -/
theorem mainEffect_S : mainEffect selS = 6.8125 := by
  simp [mainEffect, selS, Fin.sum_univ_eight]
  norm_num

/-- Drafting is largely substitutable: `Effect(T) = +0.9375` (Table 4: `+0.9`). -/
theorem mainEffect_T : mainEffect selT = 0.9375 := by
  simp [mainEffect, selT, Fin.sum_univ_eight]
  norm_num

/-! ## Simple effects conditioned on the feedback level `F = f` (Section 5.3) -/

/-- Simple effect of factor `selX` at the sub-population selected by `selCond`
(averaged over the two matching configurations at each level of `X`). -/
def simpleEffect (selX selCond : Fin 8 → Bool) : ℝ :=
  (∑ i, if selX i && selCond i then Y i else 0) / 2
    - (∑ i, if (!selX i) && selCond i then Y i else 0) / 2

/-- Search simple effect with feedback present: `ΔS(F=1) = +1.25` (Section 5.3: `+1.2`). -/
theorem simpleEffect_S_F1 : simpleEffect selS selF = 1.25 := by
  simp [simpleEffect, selS, selF, Fin.sum_univ_eight]
  norm_num

/-- Search simple effect with feedback absent: `ΔS(F=0) = +12.375` (Section 5.3: `+12.4`). -/
theorem simpleEffect_S_F0 : simpleEffect selS (fun i => !selF i) = 12.375 := by
  simp [simpleEffect, selS, selF, Fin.sum_univ_eight]
  norm_num

/-- Drafting simple effect with feedback present: `ΔT(F=1) = -2.0` (the "drafting penalty"). -/
theorem simpleEffect_T_F1 : simpleEffect selT selF = -2 := by
  simp [simpleEffect, selT, selF, Fin.sum_univ_eight]
  norm_num

/-- Drafting simple effect with feedback absent: `ΔT(F=0) = +3.875` (Section 5.3: `+3.9`). -/
theorem simpleEffect_T_F0 : simpleEffect selT (fun i => !selF i) = 3.875 := by
  simp [simpleEffect, selT, selF, Fin.sum_univ_eight]
  norm_num

/-! ## Interaction effects (difference-in-differences, Section 5.3) -/

/-- Difference-in-differences interaction of factor `selX` with feedback `F`. -/
def interaction (selX : Fin 8 → Bool) : ℝ :=
  simpleEffect selX selF - simpleEffect selX (fun i => !selF i)

/-- The `F × S` interaction is negative (substitution): `-11.125` (Section 5.3: `-11.1`). -/
theorem interaction_FS : interaction selS = -11.125 := by
  rw [interaction, simpleEffect_S_F1, simpleEffect_S_F0]
  norm_num

/-- The `F × T` interaction is negative (drafting penalty): `-5.875` (Section 5.3: `-5.9`). -/
theorem interaction_FT : interaction selT = -5.875 := by
  rw [interaction, simpleEffect_T_F1, simpleEffect_T_F0]
  norm_num

/-! ## Success metric and judge-containment cardinality bounds (Sections 2.3, 4.5) -/

/-- A translation is *Faithful* iff it compiles and its equivalence score is at least `9`. -/
def Faithful (compiles : Bool) (score : ℝ) : Prop := compiles = true ∧ score ≥ 9

/-- Consensus rate `#PassConsensus / #PassGPT` (Section 4.5). -/
def consensusRate (consensus gpt : ℕ) : ℝ := (consensus : ℝ) / (gpt : ℝ)

/-- Cardinality is monotone under inclusion (the `Pass_Consensus ⊆ Pass_GPT ⊆ Pass_Gemini`
containment of Section 4.5). -/
theorem card_le_of_subset {α : Type*} [DecidableEq α] {P Q : Finset α} (h : P ⊆ Q) :
    P.card ≤ Q.card := Finset.card_le_card h

/-- Inclusion composes across the containment chain. -/
theorem card_le_of_subset_trans {α : Type*} [DecidableEq α] {P Q R : Finset α}
    (hpq : P ⊆ Q) (hqr : Q ⊆ R) : P.card ≤ R.card :=
  (card_le_of_subset hpq).trans (card_le_of_subset hqr)

/-- Config `111` of Table 2: consensus `242` of GPT `248`, inside Gemini `291`. -/
theorem table2_config111_cardinalities :
    (242 : ℕ) ≤ 248 ∧ 248 ≤ 291 := by norm_num

/-- The Section 4.5 consensus rate for config `111` is `242/248 ≥ 0.97` (reported `97.6%`). -/
theorem consensusRate_config111 : consensusRate 242 248 ≥ (97 : ℝ) / 100 := by
  norm_num [consensusRate]

/-- Across all ten systems the consensus rate exceeds `97%` (Section 4.5, average `98.7%`);
witnessed here at the tightest reported case `242/248`. -/
theorem consensusRate_exceeds_97 : (97 : ℝ) / 100 ≤ consensusRate 242 248 := by
  norm_num [consensusRate]

end InfoGeometry.Canonical.FactorialLeanFormalization

end
