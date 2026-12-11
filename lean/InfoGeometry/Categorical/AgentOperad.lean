/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Typed operation terms and clone substitution

An operation label of arity `k` has `k` ordered input slots. `OperationTree L n`
is a term tree in `n` variables. Its substitution replaces each variable by a
term in a shared `m`-variable context. This is clone substitution: variables
may be duplicated or omitted. It is not operadic grafting, which assigns
separate input slots to each replacement and has arity equal to their sum.

The clone unit, associativity, and variable-renaming laws below are proved for
the concrete syntax. The distinct-slot layer adds a finite-slot
endomorphism operad, whose arities are finite types and whose symmetric action
is reindexing along equivalences. The numbered `Fin n` frontend remains
available for callers that need natural-number arities.
-/

universe u v w

namespace InfoGeometry.Categorical.AgentOperad

variable {Label : ℕ → Type u}

/-- Underlying polynomial functor encoding a tree with external leaves in `Slots`
and labelled arity-`k` internal nodes. -/
private def TreeArg (Label : ℕ → Type u) (Slots : Type v) :
    Slots ⊕ (Σ k : ℕ, Label k) → Type
  | .inl _ => PEmpty
  | .inr ⟨k, _⟩ => Fin k

/-- A typed operation tree whose external input slots are given by an arbitrary
type. -/
abbrev SlotTree (Label : ℕ → Type u) (Slots : Type v) := WType (TreeArg Label Slots)

/-- An interpretation assigns to every operation label a function of its
ordered inputs in a carrier `X`. -/
abbrev OperationInterpretation {Label : ℕ → Type u} (X : Type v) :=
  ∀ k, Label k → (Fin k → X) → X

/-- A planar operation tree with `n` external input slots. -/
abbrev OperationTree (Label : ℕ → Type u) (n : ℕ) := WType (TreeArg Label (Fin n))

def OperationTree.input {n : ℕ} (i : Fin n) : OperationTree Label n :=
  ⟨.inl i, PEmpty.elim⟩

def OperationTree.node {n k : ℕ} (label : Label k)
    (children : Fin k → OperationTree Label n) : OperationTree Label n :=
  ⟨.inr ⟨k, label⟩, children⟩

def SlotTree.input {Slots : Type} (slot : Slots) : SlotTree Label Slots :=
  ⟨.inl slot, PEmpty.elim⟩

def SlotTree.node {Slots : Type} {k : ℕ} (label : Label k)
    (children : Fin k → SlotTree Label Slots) : SlotTree Label Slots :=
  ⟨.inr ⟨k, label⟩, children⟩

/-- The corolla for a label: one operation vertex whose inputs are the
corresponding external slots. -/
def corolla {k : ℕ} (label : Label k) : OperationTree Label k :=
  OperationTree.node label (fun i => OperationTree.input i)

/-- Substitute an `m`-input tree into each of the `n` external input slots. -/
def substitute {n m : ℕ} (tree : OperationTree Label n)
    (replacement : Fin n → OperationTree Label m) : OperationTree Label m :=
  match tree with
  | ⟨.inl i, _⟩ => replacement i
  | ⟨.inr ⟨_, label⟩, children⟩ =>
      OperationTree.node label (fun j => substitute (children j) replacement)

/-- Rename the variables of a term along an arbitrary function. -/
def rename {n m : ℕ} (f : Fin n → Fin m) :
    OperationTree Label n → OperationTree Label m
  | ⟨.inl i, _⟩ => OperationTree.input (f i)
  | ⟨.inr ⟨_, label⟩, children⟩ =>
      OperationTree.node label (fun j => rename f (children j))

/-- Evaluate an operation term in an interpretation and an assignment of its
external variables. -/
noncomputable def evaluate {X : Type*}
    (interpret : OperationInterpretation (Label := Label) X)
    {n : ℕ} (tree : OperationTree Label n) (valuation : Fin n → X) : X :=
  WType.rec
    (motive := fun (_ : OperationTree Label n) => (Fin n → X) → X)
    (fun a _ ih ρ => match a with
      | .inl i => ρ i
      | .inr ⟨k, label⟩ => interpret k label (fun j => ih j ρ))
    tree valuation

/-- Renaming by the identity function changes no term. -/
theorem rename_id {n : ℕ} (tree : OperationTree Label n) :
    rename id tree = tree := by
  induction tree with
  | mk a f ih =>
    cases a with
    | inl i =>
        have hf : f = PEmpty.elim := funext fun x : PEmpty => x.elim
        subst hf
        rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change OperationTree.node label (fun j => rename id (f j)) =
          OperationTree.node label f
        congr 1
        funext j
        exact ih j

/-- Successive variable renamings compose in the same order as functions. -/
theorem rename_comp {n m l : ℕ} (f : Fin n → Fin m) (g : Fin m → Fin l)
    (tree : OperationTree Label n) :
    rename g (rename f tree) = rename (g ∘ f) tree := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change OperationTree.node label
            (fun j => rename g (rename f (ch j))) =
          OperationTree.node label (fun j => rename (g ∘ f) (ch j))
        congr 1
        funext j
        exact ih j

/-- Substitution by the input trees is a right unit. -/
theorem substitute_input_unit {n : ℕ} (tree : OperationTree Label n) :
    substitute tree OperationTree.input = tree := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i =>
        have hf : ch = PEmpty.elim := funext fun x : PEmpty => x.elim
        subst hf
        rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change OperationTree.node label
            (fun j => substitute (ch j) OperationTree.input) =
          OperationTree.node label ch
        apply congrArg (OperationTree.node label)
        funext j
        exact ih j

/-- Substituting for one external variable projects the replacement assigned
to that variable. -/
@[simp] theorem substitute_input {n m : ℕ} (i : Fin n)
    (replacement : Fin n → OperationTree Label m) :
    substitute (OperationTree.input i) replacement = replacement i := rfl

/-- Substitution into a corolla places each replacement in its corresponding
ordered input slot. -/
@[simp] theorem substitute_corolla {k m : ℕ} (label : Label k)
    (replacement : Fin k → OperationTree Label m) :
    substitute (corolla label) replacement = OperationTree.node label replacement := rfl

/-- Nested substitution is associative. -/
theorem substitute_assoc {n m l : ℕ} (tree : OperationTree Label n)
    (first : Fin n → OperationTree Label m)
    (second : Fin m → OperationTree Label l) :
    substitute (substitute tree first) second =
      substitute tree (fun i => substitute (first i) second) := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change OperationTree.node label
            (fun j => substitute (substitute (ch j) first) second) =
          OperationTree.node label
            (fun j => substitute (ch j) (fun i => substitute (first i) second))
        apply congrArg (OperationTree.node label)
        funext j
        exact ih j

/-- Renaming after substitution is substitution by the renamed replacements. -/
theorem rename_substitute {n m l : ℕ} (f : Fin m → Fin l)
    (tree : OperationTree Label n)
    (replacement : Fin n → OperationTree Label m) :
    rename f (substitute tree replacement) =
      substitute tree (fun i => rename f (replacement i)) := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change OperationTree.node label
            (fun j => rename f (substitute (ch j) replacement)) = _
        congr 1
        funext j
        exact ih j

/-- Substituting into a renamed term is equivalent to precomposing the
replacement family by the variable renaming. -/
theorem substitute_rename {n m l : ℕ} (f : Fin n → Fin m)
    (tree : OperationTree Label n)
    (replacement : Fin m → OperationTree Label l) :
    substitute (rename f tree) replacement =
      substitute tree (fun i => replacement (f i)) := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change OperationTree.node label
            (fun j => substitute (rename f (ch j)) replacement) = _
        congr 1
        funext j
        exact ih j

/-- Evaluation turns clone substitution of syntax into ordinary substitution
of the interpreted functions. -/
theorem evaluate_substitute {X : Type*}
    (interpret : OperationInterpretation (Label := Label) X)
    {n m : ℕ} (tree : OperationTree Label n)
    (replacement : Fin n → OperationTree Label m)
    (valuation : Fin m → X) :
    evaluate interpret (substitute tree replacement) valuation =
      evaluate interpret tree (fun i => evaluate interpret (replacement i) valuation) := by
  induction tree generalizing valuation with
  | mk a ch ih =>
    cases a with
    | inl i => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change interpret k label
            (fun j => evaluate interpret (substitute (ch j) replacement) valuation) =
          interpret k label
            (fun j => evaluate interpret (ch j) (fun i => evaluate interpret (replacement i) valuation))
        congr 1
        funext j
        exact ih j valuation

/-- Rename external slots of a variable-slot operation tree. -/
def renameSlots {Slots Slots' : Type} (f : Slots → Slots') :
    SlotTree Label Slots → SlotTree Label Slots'
  | ⟨.inl slot, _⟩ => SlotTree.input (f slot)
  | ⟨.inr ⟨_, label⟩, children⟩ =>
      SlotTree.node label (fun i => renameSlots f (children i))

@[simp] theorem renameSlots_id {Slots : Type} (tree : SlotTree Label Slots) :
    renameSlots id tree = tree := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl slot =>
        have hf : ch = PEmpty.elim := funext fun x : PEmpty => x.elim
        subst hf
        rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change SlotTree.node label (fun i => renameSlots id (ch i)) =
          SlotTree.node label ch
        congr 1
        funext i
        exact ih i

/-- Renaming a family of trees along an equality of slot types agrees with
reindexing the family along that equality. -/
@[simp] theorem renameSlots_cast_family {I : Type*} {Slots : I → Type}
    (tree : ∀ i, SlotTree Label (Slots i)) {i j : I} (h : i = j) :
    renameSlots (Equiv.cast (congrArg Slots h)) (tree i) = tree j := by
  cases h
  simp

/-- Successive slot renamings compose as functions. -/
@[simp] theorem renameSlots_comp {Slots Slots' Slots'' : Type}
    (f : Slots → Slots') (g : Slots' → Slots'') (tree : SlotTree Label Slots) :
    renameSlots g (renameSlots f tree) = renameSlots (g ∘ f) tree := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl slot => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change SlotTree.node label
            (fun i => renameSlots g (renameSlots f (ch i))) = _
        congr 1
        funext i
        exact ih i

/-- Graft a separately typed tree into each external slot. -/
def graftTree {Outer : Type} {Inner : Outer → Type}
    (tree : SlotTree Label Outer)
    (replacement : ∀ i, SlotTree Label (Inner i)) :
    SlotTree Label (Σ i, Inner i) :=
  match tree with
  | ⟨.inl i, _⟩ => renameSlots (fun j => ⟨i, j⟩) (replacement i)
  | ⟨.inr ⟨_, label⟩, children⟩ =>
      SlotTree.node label (fun j => graftTree (children j) replacement)

/-- Renaming the outer slots before grafting agrees with renaming the tagged
outer coordinate after grafting. -/
theorem graftTree_rename {Outer Outer' : Type}
    (outerMap : Outer → Outer') {Inner : Outer' → Type}
    (tree : SlotTree Label Outer)
    (replacement : ∀ i', SlotTree Label (Inner i')) :
    graftTree (renameSlots outerMap tree) replacement =
      renameSlots (fun slot : Σ i, Inner (outerMap i) =>
        (⟨outerMap slot.1, slot.2⟩ : Σ i', Inner i'))
        (graftTree tree (fun i => replacement (outerMap i))) := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i => simp [SlotTree.input, graftTree, renameSlots, Function.comp_def]
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change SlotTree.node label
            (fun j => graftTree (renameSlots outerMap (ch j)) replacement) =
          SlotTree.node label
            (fun j => renameSlots
              (fun slot : Σ i, Inner (outerMap i) =>
                (⟨outerMap slot.1, slot.2⟩ : Σ i', Inner i'))
              (graftTree (ch j) (fun i => replacement (outerMap i))))
        congr 1
        funext j
        exact ih j

/-- Grafting into the one-input identity tree is a left unit. -/
theorem graftTree_unit_left {Slots : Type} (tree : SlotTree Label Slots) :
    graftTree (SlotTree.input Unit.unit) (fun _ => tree) =
      renameSlots (fun slot => (⟨Unit.unit, slot⟩ : Σ _ : Unit, Slots)) tree := by
  rfl

/-- Grafting identity trees into every slot is a right unit, after identifying
the tagged singleton slots with the original slot type. -/
theorem graftTree_unit_right {Slots : Type} (tree : SlotTree Label Slots) :
    graftTree tree (fun _ => SlotTree.input Unit.unit) =
      renameSlots (fun slot => (⟨slot, Unit.unit⟩ : Σ _ : Slots, Unit)) tree := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl slot => rfl
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change SlotTree.node label
            (fun i => graftTree (ch i) (fun _ => SlotTree.input Unit.unit)) =
          SlotTree.node label
            (fun i => renameSlots (fun slot => (⟨slot, Unit.unit⟩ : Σ _ : Slots, Unit)) (ch i))
        congr 1
        funext i
        exact ih i

/-- Grafting is associative up to the canonical reassociation of dependent-sum
input slots. -/
theorem graftTree_assoc {Outer : Type} {Inner : Outer → Type}
    {Leaf : (Σ i, Inner i) → Type}
    (tree : SlotTree Label Outer)
    (middle : ∀ i, SlotTree Label (Inner i))
    (leaf : ∀ ij, SlotTree Label (Leaf ij)) :
    renameSlots
        (fun ijk : (Σ ij, Leaf ij) => ⟨ijk.1.1, ⟨ijk.1.2, ijk.2⟩⟩)
        (graftTree (graftTree tree middle) leaf) =
      graftTree tree (fun i => graftTree (middle i) (fun j => leaf ⟨i, j⟩)) := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i =>
        simp only [graftTree]
        rw [graftTree_rename]
        simp [renameSlots_comp, Function.comp_def]
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change SlotTree.node label
            (fun j => renameSlots
              (fun ijk : (Σ ij, Leaf ij) => ⟨ijk.1.1, ⟨ijk.1.2, ijk.2⟩⟩)
              (graftTree (graftTree (ch j) middle) leaf)) =
          SlotTree.node label
            (fun j => graftTree (ch j)
              (fun i => graftTree (middle i) (fun k => leaf ⟨i, k⟩)))
        congr 1
        funext j
        exact ih j

/-! ## Arity-changing grafting on typed input slots

The syntax above is a clone: all replacement trees have the same external
context. The following separate layer models genuine grafting. Each child has
its own slot type, and the composite input type is their dependent sum. This is
an endomorphism multicategory presentation; we state associativity using the
canonical reassociation equivalence of dependent sums. We do not claim a
`Fin n` symmetric-operad interface here.
-/

/-- An operation with a specified type of distinct input slots. -/
abbrev SlotOperation (X : Type u) (Slots : Type v) := (Slots → X) → X

/-- Operations whose input-slot types are finite. -/
abbrev FiniteSlotOperation (X : Type u) (Slots : Type v) := SlotOperation X Slots

/-- Graft one operation into each slot of an outer operation. Composite slots
are tagged by the outer slot and then the corresponding inner slot. -/
def graft {X : Type*} {Outer : Type*} {Inner : Outer → Type*}
    (outer : SlotOperation X Outer)
    (inner : ∀ i, SlotOperation X (Inner i)) :
    SlotOperation X (Σ i, Inner i) :=
  fun valuation => outer (fun i => inner i (fun j => valuation ⟨i, j⟩))

/-- Grafting preserves finiteness of input slots when the outer set and each
family of inner input sets are finite. -/
def finiteGraft {X Outer : Type*} [Fintype Outer]
    {Inner : Outer → Type*} [∀ i, Fintype (Inner i)]
    (outer : FiniteSlotOperation X Outer)
    (inner : ∀ i, FiniteSlotOperation X (Inner i)) :
    FiniteSlotOperation X (Σ i, Inner i) :=
  graft outer inner

/-- Transport an operation along a bijection of its input slots. Restricting
this action to finite slot sets gives the symmetric-group action. -/
def transportSlots {X Slots Slots' : Type*} (e : Slots ≃ Slots')
    (op : SlotOperation X Slots) : SlotOperation X Slots' :=
  fun valuation => op (fun slot => valuation (e slot))

/-- Transporting a family of operations along an equality of slot types agrees
with reindexing the family. -/
@[simp] theorem transportSlots_cast_family {X I : Type*} {Slots : I → Type*}
    (op : ∀ i, SlotOperation X (Slots i)) {i j : I} (h : i = j) :
    transportSlots (Equiv.cast (congrArg Slots h)) (op i) = op j := by
  cases h
  rfl

/-- The slot bijection induced on a grafting by an outer bijection and a
family of bijections on the respective inner slots. -/
def graftSlotsEquiv {Outer Outer' : Type*} {Inner : Outer → Type*}
    {Inner' : Outer' → Type*} (outerEquiv : Outer ≃ Outer')
    (innerEquiv : ∀ i, Inner i ≃ Inner' (outerEquiv i)) :
    (Σ i, Inner i) ≃ (Σ i', Inner' i') :=
  Equiv.sigmaCongr outerEquiv innerEquiv

/-- Reindex a family of operations along an outer bijection and transport each
inner input type to the corresponding target fiber. -/
def transportInnerEquiv {Outer Outer' : Type*} {Inner : Outer → Type*}
    {Inner' : Outer' → Type*} (outerEquiv : Outer ≃ Outer')
    (innerEquiv : ∀ i, Inner i ≃ Inner' (outerEquiv i)) (i' : Outer') :
    Inner (outerEquiv.symm i') ≃ Inner' i' :=
  (innerEquiv (outerEquiv.symm i')).trans
    (Equiv.cast (congrArg Inner' (outerEquiv.apply_symm_apply i')))

/-- Naturality of an equivalence family under transport along an equality of
indices. The explicit casts keep the source and target fibers visible. -/
theorem cast_trans_equiv_naturality {I : Type*} {A B : I → Type*}
    (F : ∀ i, A i ≃ B i) {i j : I} (h : i = j) :
    (Equiv.cast (congrArg A h)).trans (F j) =
      (F i).trans (Equiv.cast (congrArg B h)) := by
  cases h
  rfl

/-- On an outer slot in the image of the bijection, the transported fiber
equivalence reduces to the specified fiber equivalence. -/
@[simp] theorem transportInnerEquiv_apply {Outer Outer' : Type*}
    {Inner : Outer → Type*} {Inner' : Outer' → Type*}
    (outerEquiv : Outer ≃ Outer')
    (innerEquiv : ∀ i, Inner i ≃ Inner' (outerEquiv i)) (i : Outer) :
    transportInnerEquiv outerEquiv innerEquiv (outerEquiv i) =
      (Equiv.cast (congrArg Inner (outerEquiv.symm_apply_apply i))).trans (innerEquiv i) := by
  unfold transportInnerEquiv
  let h := outerEquiv.symm_apply_apply i
  have hn := cast_trans_equiv_naturality
    (A := Inner) (B := fun j => Inner' (outerEquiv j)) innerEquiv h
  simpa [h] using hn.symm

/-- Syntactic grafting is equivariant under bijections of the outer slots and
the corresponding family of inner slots. -/
theorem renameSlots_graftTree {Outer Outer' : Type}
    {Inner : Outer → Type} {Inner' : Outer' → Type}
    (outerEquiv : Outer ≃ Outer')
    (innerEquiv : ∀ i, Inner i ≃ Inner' (outerEquiv i))
    (tree : SlotTree Label Outer)
    (replacement : ∀ i, SlotTree Label (Inner i)) :
    renameSlots (graftSlotsEquiv outerEquiv innerEquiv)
        (graftTree tree replacement) =
      graftTree (renameSlots outerEquiv tree)
        (fun i' => renameSlots (transportInnerEquiv outerEquiv innerEquiv i')
          (replacement (outerEquiv.symm i'))) := by
  induction tree with
  | mk a ch ih =>
    cases a with
    | inl i =>
        let k := outerEquiv.symm (outerEquiv i)
        let h : k = i := outerEquiv.symm_apply_apply i
        have htree :
            renameSlots (Equiv.cast (congrArg Inner h)) (replacement k) = replacement i :=
          renameSlots_cast_family replacement h
        change renameSlots (graftSlotsEquiv outerEquiv innerEquiv)
            (renameSlots (fun j => (⟨i, j⟩ : Σ i', Inner i')) (replacement i)) =
          renameSlots (fun j => (⟨outerEquiv i, j⟩ : Σ i', Inner' i'))
            (renameSlots (transportInnerEquiv outerEquiv innerEquiv (outerEquiv i))
              (replacement k))
        rw [transportInnerEquiv_apply]
        change renameSlots (graftSlotsEquiv outerEquiv innerEquiv)
            (renameSlots (fun j => (⟨i, j⟩ : Σ i', Inner i')) (replacement i)) =
          renameSlots (fun j => (⟨outerEquiv i, j⟩ : Σ i', Inner' i'))
            (renameSlots (innerEquiv i ∘ Equiv.cast (congrArg Inner h)) (replacement k))
        rw [← renameSlots_comp]
        rw [htree]
        simp [graftSlotsEquiv, Equiv.sigmaCongr, Equiv.sigmaCongrRight,
          Equiv.sigmaCongrLeft, Function.comp_def]
    | inr kl =>
        rcases kl with ⟨k, label⟩
        change SlotTree.node label
            (fun j => renameSlots (graftSlotsEquiv outerEquiv innerEquiv)
              (graftTree (ch j) replacement)) =
          SlotTree.node label
            (fun j => graftTree (renameSlots outerEquiv (ch j))
              (fun i' => renameSlots (transportInnerEquiv outerEquiv innerEquiv i')
                (replacement (outerEquiv.symm i'))))
        congr 1
        funext j
        exact ih j

/-- Reindexing grafted operations agrees with reindexing the outer operation
and each child separately. -/
theorem transportSlots_graft {X Outer Outer' : Type*}
    {Inner : Outer → Type*} {Inner' : Outer' → Type*}
    (outerEquiv : Outer ≃ Outer')
    (innerEquiv : ∀ i, Inner i ≃ Inner' (outerEquiv i))
    (outer : SlotOperation X Outer)
    (inner : ∀ i, SlotOperation X (Inner i)) :
    transportSlots (graftSlotsEquiv outerEquiv innerEquiv) (graft outer inner) =
      graft (transportSlots outerEquiv outer)
        (fun i' => transportSlots (transportInnerEquiv outerEquiv innerEquiv i')
          (inner (outerEquiv.symm i'))) := by
  funext valuation
  change outer (fun i => inner i (fun j =>
      valuation (graftSlotsEquiv outerEquiv innerEquiv ⟨i, j⟩))) =
    outer (fun i => transportSlots (transportInnerEquiv outerEquiv innerEquiv
      (outerEquiv i)) (inner (outerEquiv.symm (outerEquiv i)))
        (fun j' => valuation ⟨outerEquiv i, j'⟩))
  apply congrArg outer
  funext i
  let k := outerEquiv.symm (outerEquiv i)
  let h : k = i := outerEquiv.symm_apply_apply i
  have hop :
      transportSlots (Equiv.cast (congrArg Inner h)) (inner k) = inner i :=
    transportSlots_cast_family inner h
  rw [transportInnerEquiv_apply]
  have hEval := congrArg
    (fun operation : SlotOperation X (Inner i) =>
      operation (fun j => valuation ⟨outerEquiv i, innerEquiv i j⟩)) hop
  calc
    inner i (fun j => valuation (graftSlotsEquiv outerEquiv innerEquiv ⟨i, j⟩)) =
        inner i (fun j => valuation ⟨outerEquiv i, innerEquiv i j⟩) := by
      simp [graftSlotsEquiv, Equiv.sigmaCongr, Equiv.sigmaCongrRight,
        Equiv.sigmaCongrLeft]
    _ = transportSlots ((Equiv.cast (congrArg Inner h)).trans (innerEquiv i))
          (inner k) (fun j' => valuation ⟨outerEquiv i, j'⟩) := by
      simpa [transportSlots, Equiv.trans_apply] using hEval.symm

/-- Slot transport respects identity equivalences. -/
theorem transportSlots_refl {X Slots : Type*} (op : SlotOperation X Slots) :
    transportSlots (Equiv.refl Slots) op = op := rfl

/-- Slot transport composes in the same order as the slot equivalences. -/
theorem transportSlots_trans {X Slots Slots' Slots'' : Type*}
    (e : Slots ≃ Slots') (f : Slots' ≃ Slots'')
    (op : SlotOperation X Slots) :
    transportSlots f (transportSlots e op) = transportSlots (e.trans f) op := rfl

/-- The unit operation has one input slot. -/
def slotUnit {X : Type*} : SlotOperation X Unit :=
  fun valuation => valuation Unit.unit

/-- Grafting into the unary unit leaves the operation unchanged, after the
canonical equivalence `Unit × Slots ≃ Slots`. -/
theorem graft_unit_outer {X Slots : Type*} (op : SlotOperation X Slots)
    (valuation : (Σ _ : Unit, Slots) → X) :
    graft (slotUnit (X := X)) (fun _ => op) valuation =
      op (fun slot => valuation ⟨Unit.unit, slot⟩) := rfl

/-- Grafting unary units into every slot leaves the operation unchanged on the
canonical slot equivalence `Slots × Unit ≃ Slots`. -/
theorem graft_unit_inner {X Slots : Type*} (op : SlotOperation X Slots)
    (valuation : (Σ _slot : Slots, Unit) → X) :
    graft op (fun _ => slotUnit (X := X)) valuation =
      op (fun _slot => valuation ⟨_slot, Unit.unit⟩) := rfl

/-- Associativity of arity-changing grafting, with the two composite slot
types identified by dependent-sum reassociation. -/
theorem graft_assoc {X : Type*} {Outer : Type*} {Inner : Outer → Type*}
    {Leaf : (Σ i, Inner i) → Type*}
    (outer : SlotOperation X Outer)
    (middle : ∀ i, SlotOperation X (Inner i))
    (leaf : ∀ ij, SlotOperation X (Leaf ij))
    (valuation : (Σ i, Σ j, Leaf ⟨i, j⟩) → X) :
    graft (graft outer middle) leaf
        (fun ijk => valuation ⟨ijk.1.1, ⟨ijk.1.2, ijk.2⟩⟩) =
      graft outer (fun i => graft (middle i)
        (fun j => leaf ⟨i, j⟩)) valuation := rfl

/-- Grafting respects pointwise equality of the outer operation and every
inner operation. -/
theorem graft_congr {X Outer : Type*} {Inner : Outer → Type*}
    {outer₁ outer₂ : SlotOperation X Outer}
    {inner₁ inner₂ : ∀ i, SlotOperation X (Inner i)}
    (houter : outer₁ = outer₂) (hinner : ∀ i, inner₁ i = inner₂ i) :
    graft outer₁ inner₁ = graft outer₂ inner₂ := by
  cases houter
  funext valuation
  apply congrArg outer₁
  funext i
  exact congrArg (fun f => f (fun j => valuation ⟨i, j⟩)) (hinner i)

/-! ## Numbered finite arities

This frontend numbers each operation's inputs by `Fin n`. Grafting still
returns the dependent-sum slot type; `finSigmaSlotsEquiv` identifies that
finite set with `Fin (∑ i, arity i)`. Keeping the sum carrier during
composition retains the canonical associativity and permutation coherence
proved above, while callers can explicitly convert to numbered slots.
-/

/-- Operations with exactly `n` ordered input slots. -/
abbrev FinArityOperation (X : Type u) (n : ℕ) := SlotOperation X (Fin n)

/-- The unary identity operation in the numbered one-slot presentation. -/
def finUnaryUnit {X : Type*} : FinArityOperation X 1 :=
  fun valuation => valuation 0

/-- Grafting an operation with `n` inputs into a family of operations with
possibly different finite arities. The composite has the tagged sum of those
input slots. -/
def finArityGraft {X : Type*} {n : ℕ} (outer : FinArityOperation X n)
    (arity : Fin n → ℕ)
    (inner : ∀ i, FinArityOperation X (arity i)) :
    SlotOperation X (Σ i : Fin n, Fin (arity i)) :=
  graft outer inner

/-- The numbered unary unit is a left unit for grafting, with the composite
slot explicitly identified by its unique outer position. -/
theorem finArityGraft_unit_outer {X : Type*} {m : ℕ}
    (op : FinArityOperation X m)
    (valuation : (Σ _ : Fin 1, Fin m) → X) :
    finArityGraft finUnaryUnit (fun _ : Fin 1 => m) (fun _ => op) valuation =
      op (fun j => valuation ⟨0, j⟩) := rfl

/-- Grafting numbered unary units is a right unit, with the composite slot
identified by the unique position in each inner operation. -/
theorem finArityGraft_unit_inner {X : Type*} {n : ℕ}
    (op : FinArityOperation X n)
    (valuation : (Σ _i : Fin n, Fin 1) → X) :
    graft op (fun _ : Fin n => finUnaryUnit) valuation =
      op (fun i => valuation ⟨i, 0⟩) := rfl

/-- The dependent-sum input carrier of a finite-arity graft is finite and has
cardinality equal to the sum of the child arities. -/
theorem finArityGraft_slots_card (n : ℕ) (arity : Fin n → ℕ) :
    Fintype.card (Σ i : Fin n, Fin (arity i)) = ∑ i : Fin n, arity i := by
  simp

/-- The canonical lexicographic numbering of the dependent-sum graft slots by
`Fin` of the total arity, given computably by Mathlib's `finSigmaFinEquiv`.
Composition itself uses the dependent sum so associativity does not depend on
converting to numbered slots. -/
def finSigmaSlotsEquiv (n : ℕ) (arity : Fin n → ℕ) :
    (Σ i : Fin n, Fin (arity i)) ≃ Fin (∑ i : Fin n, arity i) :=
  finSigmaFinEquiv

/-- Explicit computable index readout for `finSigmaSlotsEquiv`: the slot
`⟨k.1, k.2⟩` maps to the prefix sum of preceding arities plus `k.2`. -/
@[simp] theorem finSigmaSlotsEquiv_apply {n : ℕ} {arity : Fin n → ℕ}
    (k : Σ i : Fin n, Fin (arity i)) :
    (finSigmaSlotsEquiv n arity k : ℕ) =
      ∑ i : Fin k.1, arity (Fin.castLE k.1.2.le i) + k.2 :=
  finSigmaFinEquiv_apply k

/-- Explicit computable index readout for `finSigmaSlotsEquiv` on a single
outer slot (`Fin 1`). -/
theorem finSigmaSlotsEquiv_one {arity : Fin 1 → ℕ}
    (ij : Σ i : Fin 1, Fin (arity i)) :
    (finSigmaSlotsEquiv 1 arity ij : ℕ) = ij.2 :=
  finSigmaFinEquiv_one ij

/-- Reindex an `n`-ary operation by a permutation of its input positions. -/
def permuteFinArity {X : Type*} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (op : FinArityOperation X n) : FinArityOperation X n :=
  transportSlots σ op

@[simp] theorem permuteFinArity_refl {X : Type*} {n : ℕ}
    (op : FinArityOperation X n) :
    permuteFinArity (Equiv.refl (Fin n)) op = op :=
  transportSlots_refl op

@[simp] theorem permuteFinArity_trans {X : Type*} {n : ℕ}
    (σ τ : Equiv.Perm (Fin n)) (op : FinArityOperation X n) :
    permuteFinArity τ (permuteFinArity σ op) =
      permuteFinArity (σ.trans τ) op :=
  transportSlots_trans σ τ op

/-- Finite-arity grafting is the restriction of the already-proved general
grafting operation, so its reassociated composite-slot law is inherited
without losing the tags identifying each input branch. -/
theorem finArityGraft_assoc {X : Type*} {n : ℕ}
    (outer : FinArityOperation X n)
    (middleArity : Fin n → ℕ)
    (middle : ∀ i, FinArityOperation X (middleArity i))
    (leafArity : (Σ i : Fin n, Fin (middleArity i)) → ℕ)
    (leaf : ∀ ij, FinArityOperation X (leafArity ij))
    (valuation : (Σ i : Fin n, Σ j : Fin (middleArity i),
      Fin (leafArity ⟨i, j⟩)) → X) :
    graft (finArityGraft outer middleArity middle) leaf
        (fun ijk => valuation ⟨ijk.1.1, ⟨ijk.1.2, ijk.2⟩⟩) =
      graft outer (fun i => graft (middle i)
        (fun j => leaf ⟨i, j⟩)) valuation := by
  exact graft_assoc outer middle leaf valuation

/-- Grafting is equivariant under a permutation of the outer numbered slots
and a compatible family of permutations of each child arity. -/
theorem finArityGraft_equivariant {X : Type*} {n n' : ℕ}
    (outerEquiv : Fin n ≃ Fin n')
    {arity : Fin n → ℕ} {arity' : Fin n' → ℕ}
    (innerEquiv : ∀ i, Fin (arity i) ≃ Fin (arity' (outerEquiv i)))
    (outer : FinArityOperation X n)
    (inner : ∀ i, FinArityOperation X (arity i)) :
    transportSlots (graftSlotsEquiv outerEquiv innerEquiv)
        (finArityGraft outer arity inner) =
      graft (transportSlots outerEquiv outer)
        (fun i' => transportSlots
          (@transportInnerEquiv (Fin n) (Fin n') (fun i => Fin (arity i))
            (fun i' => Fin (arity' i')) outerEquiv innerEquiv i')
          (inner (outerEquiv.symm i'))) := by
  simpa [finArityGraft] using
    (transportSlots_graft
      (Inner := fun i => Fin (arity i))
      (Inner' := fun i' => Fin (arity' i'))
      outerEquiv innerEquiv outer inner)

/-- The equivalence between numbered composite inputs induced by an outer
reindexing and compatible reindexings of every inner input set. -/
def finArityGraftSlotsEquiv {n n' : ℕ}
    (outerEquiv : Fin n ≃ Fin n')
    {arity : Fin n → ℕ} {arity' : Fin n' → ℕ}
    (innerEquiv : ∀ i, Fin (arity i) ≃ Fin (arity' (outerEquiv i))) :
    Fin (∑ i, arity i) ≃ Fin (∑ i', arity' i') :=
  (finSigmaSlotsEquiv n arity).symm.trans
    ((graftSlotsEquiv outerEquiv innerEquiv).trans
      (finSigmaSlotsEquiv n' arity'))

/-- Present the dependent-sum graft of numbered operations on the numbered
`Fin` carrier of its total arity. The chosen enumeration is explicit in the
definition, so later reindexing laws can state exactly which numbering they
preserve. -/
def finArityGraftNumbered {X : Type*} {n : ℕ}
    (outer : FinArityOperation X n)
    (arity : Fin n → ℕ)
    (inner : ∀ i, FinArityOperation X (arity i)) :
    FinArityOperation X (∑ i, arity i) :=
  transportSlots (finSigmaSlotsEquiv n arity) (finArityGraft outer arity inner)

/-- Numbered grafting is equivariant for the induced equivalence on total
arity. This is the compatibility between the finite-set operad composition
and its `Fin n` presentation. -/
theorem finArityGraftNumbered_equivariant {X : Type*} {n n' : ℕ}
    (outerEquiv : Fin n ≃ Fin n')
    {arity : Fin n → ℕ} {arity' : Fin n' → ℕ}
    (innerEquiv : ∀ i, Fin (arity i) ≃ Fin (arity' (outerEquiv i)))
    (outer : FinArityOperation X n)
    (inner : ∀ i, FinArityOperation X (arity i)) :
    transportSlots (finArityGraftSlotsEquiv outerEquiv innerEquiv)
        (finArityGraftNumbered outer arity inner) =
      finArityGraftNumbered (transportSlots outerEquiv outer) arity'
        (fun i' => transportSlots
          (@transportInnerEquiv (Fin n) (Fin n') (fun i => Fin (arity i))
            (fun i' => Fin (arity' i')) outerEquiv innerEquiv i')
          (inner (outerEquiv.symm i'))) := by
  unfold finArityGraftNumbered finArityGraftSlotsEquiv
  have hcomp :
      (finSigmaSlotsEquiv n arity).trans
          ((finSigmaSlotsEquiv n arity).symm.trans
            ((graftSlotsEquiv outerEquiv innerEquiv).trans
              (finSigmaSlotsEquiv n' arity'))) =
        (graftSlotsEquiv outerEquiv innerEquiv).trans
          (finSigmaSlotsEquiv n' arity') := by
    ext x
    simp [Equiv.trans_apply]
  rw [transportSlots_trans, hcomp, ← transportSlots_trans,
    finArityGraft_equivariant]
  rfl

/-! ## Bundled symmetric operad on finite slot types

The dependent-sum slot presentation is itself the canonical arity object for
composition: no enumeration of a finite sum is chosen. The structure below
records the symmetric action, unary unit, composition, and their coherence
laws for a family indexed by finite types. -/

/-- Reassociate the dependent-sum slot type used by two successive grafts. -/
def sigmaAssocEquiv {Outer : Type*} {Inner : Outer → Type*}
    {Leaf : (Σ i, Inner i) → Type*} :
    (Σ ij : (Σ i, Inner i), Leaf ij) ≃
      (Σ i, Σ j : Inner i, Leaf ⟨i, j⟩) where
  toFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv := by intro x; cases x with | mk ij k => cases ij; rfl
  right_inv := by intro x; cases x with | mk i jk => cases jk; rfl

/-- The unit outer slot is removed from the dependent-sum input type. -/
def unitSigmaEquiv (Slots : Type*) : (Σ _ : Unit, Slots) ≃ Slots where
  toFun x := x.2
  invFun x := ⟨Unit.unit, x⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

/-- The unit inner slot is removed from the dependent-sum input type. -/
def sigmaUnitEquiv (Slots : Type*) : (Σ _slot : Slots, Unit) ≃ Slots where
  toFun x := x.1
  invFun x := ⟨x, Unit.unit⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

/-- The endomorphism operad laws of a type `X`: operations are functions from all
assignments of finite input slots to `X`, with composition given by distinct-slot graft
and symmetric action by equivalence transport. -/
theorem endomorphismOperad (X : Type w) :
    (∀ {Slots : Type} (op : SlotOperation X Slots),
      transportSlots (Equiv.refl Slots) op = op) ∧
    (∀ {Slots Slots' Slots'' : Type}
      (e : Slots ≃ Slots') (f : Slots' ≃ Slots'') (op : SlotOperation X Slots),
      transportSlots f (transportSlots e op) = transportSlots (e.trans f) op) ∧
    (∀ {Slots : Type} (op : SlotOperation X Slots),
      transportSlots (unitSigmaEquiv Slots) (graft (slotUnit (X := X)) (fun _ => op)) = op) ∧
    (∀ {Slots : Type} (op : SlotOperation X Slots),
      transportSlots (sigmaUnitEquiv Slots) (graft op (fun _ => slotUnit (X := X))) = op) ∧
    (∀ {Outer : Type} {Inner : Outer → Type} {Leaf : (Σ i, Inner i) → Type}
      (outer : SlotOperation X Outer) (middle : ∀ i, SlotOperation X (Inner i))
      (leaf : ∀ ij, SlotOperation X (Leaf ij)),
      transportSlots sigmaAssocEquiv (graft (graft outer middle) leaf) =
        graft outer (fun i => graft (middle i) (fun j => leaf ⟨i, j⟩))) ∧
    (∀ {Outer Outer' : Type} {Inner : Outer → Type} {Inner' : Outer' → Type}
      (outerEquiv : Outer ≃ Outer')
      (innerEquiv : ∀ i, Inner i ≃ Inner' (outerEquiv i))
      (outer : SlotOperation X Outer) (inner : ∀ i, SlotOperation X (Inner i)),
      transportSlots (graftSlotsEquiv outerEquiv innerEquiv) (graft outer inner) =
        graft (transportSlots outerEquiv outer)
          (fun i' => transportSlots (transportInnerEquiv outerEquiv innerEquiv i')
            (inner (outerEquiv.symm i')))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Slots op
    exact transportSlots_refl op
  · intro Slots Slots' Slots'' e f op
    exact transportSlots_trans e f op
  · intro Slots op
    funext valuation
    simp [transportSlots, graft, slotUnit, unitSigmaEquiv]
  · intro Slots op
    funext valuation
    simp [transportSlots, graft, slotUnit, sigmaUnitEquiv]
  · intro Outer Inner Leaf outer middle leaf
    funext valuation
    exact graft_assoc outer middle leaf valuation
  · intro Outer Outer' Inner Inner' outerEquiv innerEquiv outer inner
    exact transportSlots_graft outerEquiv innerEquiv outer inner

end InfoGeometry.Categorical.AgentOperad
