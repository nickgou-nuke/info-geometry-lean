/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Digit436.Synthesis
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.RelClasses

@[expose] public section

/-!
# The supplied dependency diagram and an exact descent criterion

The finite diagram has the edges and levels listed in the attachment.
Its order property is a graph statement. A separate theorem characterizes
when an observable descends through a surjective map. No universal
observable system is inferred from acyclicity.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.DescentPoset

inductive Node
  | alpha0 | alpha1 | alpha2
  | beta1 | beta2 | beta3 | beta4
  | gamma1 | gamma2 | gamma3
  | delta1 | delta2 | delta3
  | omega
  deriving DecidableEq

instance : Fintype Node where
  elems := {.alpha0, .alpha1, .alpha2, .beta1, .beta2, .beta3, .beta4,
    .gamma1, .gamma2, .gamma3, .delta1, .delta2, .delta3, .omega}
  complete := by intro n; cases n <;> simp

def level : Node → ℕ
  | .alpha0 => 0
  | .alpha1 | .alpha2 => 1
  | .beta1 | .beta2 | .beta3 | .beta4 => 2
  | .gamma1 | .gamma2 | .gamma3 => 3
  | .delta1 | .delta2 | .delta3 => 4
  | .omega => 5

/-- The 24 directed edges in the proposed diagram. -/
def edge : Node → Node → Bool
  | .alpha0, .alpha1 | .alpha0, .alpha2 => true
  | .alpha1, .beta1 | .alpha1, .beta2 | .alpha1, .beta3 => true
  | .alpha2, .beta2 | .alpha2, .beta3 | .alpha2, .beta4 => true
  | .beta1, .gamma1 | .beta1, .gamma3 => true
  | .beta2, .gamma1 | .beta2, .gamma2 => true
  | .beta3, .gamma2 | .beta3, .gamma3 => true
  | .beta4, .gamma2 | .beta4, .delta3 => true
  | .gamma1, .delta1 => true
  | .gamma2, .delta1 | .gamma2, .delta2 => true
  | .gamma3, .delta2 | .gamma3, .delta3 => true
  | .delta1, .omega | .delta2, .omega | .delta3, .omega => true
  | _, _ => false

def Edge (a b : Node) : Prop := edge a b = true

abbrev Reach := Relation.TransGen Edge

theorem node_count : Fintype.card Node = 14 := by decide

theorem edge_count :
    ((Finset.univ : Finset (Node × Node)).filter (fun p => edge p.1 p.2 = true)).card = 24 :=
  by decide

theorem edge_level {a b : Node} (h : Edge a b) : level a < level b := by
  cases a <;> cases b <;> simp [Edge, edge] at h <;> simp [level] <;> omega

theorem reach_level {a b : Node} (h : Reach a b) : level a < level b := by
  induction h with
  | single h => exact edge_level h
  | tail _ hbc ih => exact lt_trans ih (edge_level hbc)

theorem reach_irrefl (a : Node) : ¬ Reach a a :=
  fun h => (Nat.lt_irrefl _) (reach_level h)

theorem reach_asymm {a b : Node} (h : Reach a b) : ¬ Reach b a :=
  fun h' => Nat.lt_asymm (reach_level h) (reach_level h')

theorem reach_trans {a b c : Node} (hab : Reach a b) (hbc : Reach b c) : Reach a c :=
  hab.trans hbc

instance : IsStrictOrder Node Reach where
  irrefl := reach_irrefl
  trans _ _ _ := reach_trans

/-- The reflexive closure gives a native partial order. -/
instance : PartialOrder Node := partialOrderOfSO Reach

theorem le_iff (a b : Node) : a ≤ b ↔ a = b ∨ Reach a b := Iff.rfl

theorem level_monotone : Monotone level := by
  intro a b h
  rcases h with rfl | h
  · exact le_rfl
  · exact (reach_level h).le

/-- Distinct nodes on one level are incomparable. -/
theorem same_level_incomparable {a b : Node} (hab : a ≠ b) (hl : level a = level b) :
    ¬ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · rintro (he | h)
    · exact hab he
    · have hlt := reach_level h
      omega
  · rintro (he | h)
    · exact hab he.symm
    · have hlt := reach_level h
      omega

section Descent

variable {X Y Z : Type*} (q : X → Y) (f : X → Z)

/-- Surjectivity makes a descended observable unique. -/
theorem descent_unique (hq : Function.Surjective q) {g h : Y → Z}
    (hg : g ∘ q = f) (hh : h ∘ q = f) : g = h :=
  hq.injective_comp_right (hg.trans hh.symm)

/-- Constant values on fibers are necessary and sufficient for unique descent.
Surjectivity removes any need for an inhabited codomain assumption. -/
theorem unique_descent_iff (hq : Function.Surjective q) :
    (∃! g : Y → Z, g ∘ q = f) ↔ Function.FactorsThrough f q := by
  constructor
  · rintro ⟨g, hg, _⟩ a b hab
    exact (congrFun hg a).symm.trans ((congrArg g hab).trans (congrFun hg b))
  · intro hf
    let g : Y → Z := f ∘ Function.surjInv hq
    have hg : g ∘ q = f := by
      funext a
      exact hf (Function.surjInv_eq hq (q a))
    refine ⟨g, hg, ?_⟩
    intro h hh
    exact descent_unique q f hq hh hg

/-- One colliding pair with unequal observations prevents every readout. -/
theorem no_descent_of_witness (a b : X) (hq : q a = q b) (hf : f a ≠ f b) :
    ¬ ∃ g : Y → Z, g ∘ q = f := by
  rintro ⟨g, hg⟩
  exact hf ((congrFun hg a).symm.trans ((congrArg g hq).trans (congrFun hg b)))

end Descent

open CantorLattice PointCount
open InfoGeometry.Algebra

/-- The earlier Clifford obstruction is a failure of native FactorsThrough. -/
theorem arithmetic_not_factorsThrough_clifford (n : ℕ) :
    ¬ Function.FactorsThrough
      (fun w : Word (n + 1) => Fintype.card (Fiber 3 (CantorLattice.code (n + 1) w)))
      (fun w : Word (n + 1) =>
        WordClifford.project WordClifford.bitForm (WordClifford.address (n + 1) w)) := by
  intro h
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).mp h
  apply Synthesis.no_clifford_readout n
  exact ⟨g, fun w => (congrFun hg w).symm⟩

end InfoGeometry.Arithmetic.DescentPoset
