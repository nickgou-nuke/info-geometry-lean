/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Typed derivations and conditioning in a binary stochastic grammar

The depth recursion models termination up to a bound. We prove monotonicity
and bounds directly on the recursion. A finite forest can be a strict
selection of the derivations of the given sentence.
-/

noncomputable section

namespace InfoGeometry.LLM.FiniteParseForest

universe u v
variable {N : Type u} {V : Type v}

/-- A derivation carries its root category. Child types enforce the two
input categories of each ordered binary rule. -/
inductive Tree (N : Type u) (V : Type v) : N → Type (max u v) where
  | leaf (a : N) (x : V) : Tree N V a
  | fork (a b c : N) (l : Tree N V b) (r : Tree N V c) : Tree N V a

/-- Ordered terminal string. -/
def Tree.tokens {a : N} (t : Tree N V a) : List V :=
  Tree.rec (motive := fun _ _ => List V)
    (fun _ x => [x]) (fun _ _ _ _ _ l r => l ++ r) t

variable [Fintype N] [Fintype V]

/-- A PCFG with terminal and binary rules. A rule of weight zero is forbidden. -/
structure Grammar (N : Type u) (V : Type v) [Fintype N] [Fintype V] where
  emit : N → V → ℝ
  split : N → N → N → ℝ
  emit_nonneg : ∀ a x, 0 ≤ emit a x
  split_nonneg : ∀ a b c, 0 ≤ split a b c
  normalized : ∀ a, (∑ x, emit a x) + (∑ b, ∑ c, split a b c) = 1

namespace Grammar

variable (g : Grammar N V)

/-- A tree's weight is the product of its rule probabilities. -/
def weight {a : N} (t : Tree N V a) : ℝ :=
  Tree.rec (motive := fun _ _ => ℝ)
    g.emit (fun a b c _ _ l r => g.split a b c * l * r) t

theorem weight_nonneg {a : N} (t : Tree N V a) : 0 ≤ g.weight t := by
  induction t with
  | leaf a x => exact g.emit_nonneg a x
  | fork a b c l r hl hr => exact mul_nonneg (mul_nonneg (g.split_nonneg a b c) hl) hr

/-- One simultaneous step of the termination probability recursion. -/
def step (q : N → ℝ) (a : N) : ℝ :=
  (∑ x, g.emit a x) + ∑ b, ∑ c, g.split a b c * q b * q c

theorem step_mono {q r : N → ℝ} (hq : ∀ a, 0 ≤ q a) (h : ∀ a, q a ≤ r a) (a : N) :
    g.step q a ≤ g.step r a := by
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h b) (g.split_nonneg a b c))
    (h c) (hq c) (mul_nonneg (g.split_nonneg a b c) ((hq b).trans (h b)))

/-- A zero budget accepts no tree. One round permits terminal rules. -/
def mass (n : ℕ) : N → ℝ :=
  Nat.rec (motive := fun _ => N → ℝ) (fun _ => 0) (fun _ q => g.step q) n

theorem mass_nonneg (n : ℕ) (a : N) : 0 ≤ g.mass n a := by
  induction n generalizing a with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (Finset.sum_nonneg fun x _ => g.emit_nonneg a x)
      (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
        mul_nonneg (mul_nonneg (g.split_nonneg a b c) (ih b)) (ih c))

theorem mass_le_one (n : ℕ) (a : N) : g.mass n a ≤ 1 := by
  induction n generalizing a with
  | zero => exact zero_le_one
  | succ n ih =>
    calc
      g.mass (n + 1) a ≤ g.step (fun _ => 1) a := g.step_mono (g.mass_nonneg n) ih a
      _ = 1 := by simpa only [step, mul_one] using g.normalized a

theorem mass_mono (a : N) : Monotone (fun n => g.mass n a) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing a with
  | zero => exact g.mass_nonneg 1 a
  | succ n ih => exact g.step_mono (g.mass_nonneg n) ih a

/-- Index a selected finite collection of distinct parses of one sentence.
Positive evidence is needed before conditioning on this forest. -/
structure Forest (a : N) (sentence : List V) (D : Type*) [Fintype D] where
  parse : D → Tree N V a
  distinct : Function.Injective parse
  spells : ∀ d, (parse d).tokens = sentence
  evidence : 0 < ∑ d, g.weight (parse d)

end Grammar

/-- Local rule normalization alone cannot force a finite expansion. -/
def splitOnly : Grammar Unit Unit where
  emit := fun _ _ => 0
  split := fun _ _ _ => 1
  emit_nonneg := fun _ _ => le_rfl
  split_nonneg := fun _ _ _ => zero_le_one
  normalized := by intro a; simp

theorem splitOnly_mass (n : ℕ) (a : Unit) : splitOnly.mass n a = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change splitOnly.step (splitOnly.mass n) a = 0
    have he : ∀ b x, splitOnly.emit b x = 0 := fun _ _ => rfl
    simp [Grammar.step, he, ih]

end InfoGeometry.LLM.FiniteParseForest

namespace InfoGeometry.LLM.AmbiguousSentence

open FiniteParseForest FiniteParseForest.Grammar

/-- A productive grammar with two distinct parses for the same sentence. -/
def grammar : Grammar Unit Unit where
  emit := fun _ _ => 1 / 2
  split := fun _ _ _ => 1 / 2
  emit_nonneg := by intros; norm_num
  split_nonneg := by intros; norm_num
  normalized := by intro a; norm_num

def alternatives : Bool → Tree Unit Unit ()
  | false => .fork () () () (.fork () () () (.leaf () ()) (.leaf () ())) (.leaf () ())
  | true => .fork () () () (.leaf () ()) (.fork () () () (.leaf () ()) (.leaf () ()))

theorem tree_weight (d : Bool) : grammar.weight (alternatives d) = 1 / 32 := by
  cases d <;> norm_num [alternatives, Grammar.weight, grammar]

def forest : Forest grammar () [(), (), ()] Bool where
  parse := alternatives
  distinct := by
    intro i j
    cases i <;> cases j <;> simp [alternatives]
  spells := by
    intro d
    cases d <;> rfl
  evidence := by norm_num [Fintype.sum_bool, tree_weight]

end InfoGeometry.LLM.AmbiguousSentence
