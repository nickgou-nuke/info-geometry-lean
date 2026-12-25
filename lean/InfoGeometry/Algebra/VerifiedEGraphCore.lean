/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import InfoGeometry.Algebra.OpAlgEGraph

/-!
# Native Verified E-Graph Core (`VerifiedEGraphCore`)

Domain-agnostic, kernel-verified equality-saturation engine parameterized by
`NodeOps` and `Extractable` typeclasses (following the OptiSat design pattern
with zero external dependencies):

1. `UnionFind`: path-bounded union-find (`root`, `add`, `merge`) with
   `ConsistentUF` invariants (`root_sound`, `consistentUF_merge`, `consistentUF_add`).
2. `EGraph Op`: canonicalization, lookup, hashconsed `addNode`, `merge`, and
   `congruenceStep` with `congruence_eq` and `congruenceStep_sound`.
3. `Extractable`: verified minimum-cost expression extraction (`extractFuel` and
   `extractFuel_sound`).
4. `OpAlgENode`: concrete instance for noncommutative `OpAlgEGraph.OpAlgExpr`
   over any unital associative `[Ring R]` with `P * P = P`.
-/

namespace InfoGeometry.Algebra.VerifiedEGraphCore

open InfoGeometry.Algebra.OpAlgEGraph

/-- Equivalence-class identifier in an E-Graph. -/
abbrev EClassId := Nat

/-- Domain-agnostic syntactic e-node operations. -/
class NodeOps (Op : Type) where
  children : Op → List EClassId
  mapChildren : (EClassId → EClassId) → Op → Op
  localCost : Op → Nat
  mapChildren_id : ∀ n, mapChildren id n = n
  mapChildren_comp : ∀ f g n,
    mapChildren f (mapChildren g n) = mapChildren (fun x => f (g x)) n

/-- Semantic denotation laws for `NodeOps Op` over value carrier `Val`. -/
class NodeSem (Op : Type) (Val : Type*) [NodeOps Op] where
  evalNode : (EClassId → Val) → Op → Val
  evalNode_congr : ∀ {v₁ v₂ : EClassId → Val} {n : Op},
    (∀ c ∈ NodeOps.children n, v₁ c = v₂ c) → evalNode v₁ n = evalNode v₂ n
  evalNode_mapChildren : ∀ (v : EClassId → Val) (f : EClassId → EClassId) (n : Op),
    evalNode v (NodeOps.mapChildren f n) = evalNode (fun c => v (f c)) n

/-- Array-backed union-find forest. -/
structure UnionFind where
  parent : Array EClassId := #[]
deriving Repr, Inhabited

/-- Empty union-find structure. -/
def UnionFind.empty : UnionFind := ⟨#[]⟩

/-- Fuel-bounded root lookup inside `UnionFind`. -/
def UnionFind.rootFuel (uf : UnionFind) : Nat → EClassId → EClassId
  | 0, id => id
  | fuel + 1, id =>
      if h : id < uf.parent.size then
        let p := uf.parent[id]'h
        if p == id then id else uf.rootFuel fuel p
      else id

/-- Canonical root lookup with fuel equal to `uf.parent.size`. -/
def UnionFind.root (uf : UnionFind) (id : EClassId) : EClassId :=
  uf.rootFuel uf.parent.size id

/-- Allocate a fresh singleton e-class and return its ID. -/
def UnionFind.add (uf : UnionFind) : UnionFind × EClassId :=
  let id := uf.parent.size
  ({ parent := uf.parent.push id }, id)

/-- Union the roots of `a` and `b`. -/
def UnionFind.merge (uf : UnionFind) (a b : EClassId) : UnionFind :=
  let ra := uf.root a
  let rb := uf.root b
  if ra == rb then uf
  else if h : rb < uf.parent.size then
    { parent := uf.parent.set rb ra h }
  else uf

/-- Every valid class ID shares the same semantic denotation as its parent. -/
def ConsistentUF {Val : Type*} (uf : UnionFind) (v : EClassId → Val) : Prop :=
  ∀ id, (h : id < uf.parent.size) → v (uf.parent[id]'h) = v id

theorem consistentUF_empty {Val : Type*} (v : EClassId → Val) :
    ConsistentUF UnionFind.empty v := by
  intro id h
  cases h

theorem rootFuel_sound {Val : Type*} (uf : UnionFind) (v : EClassId → Val)
    (hc : ConsistentUF uf v) :
    ∀ (fuel : Nat) (id : EClassId), v (uf.rootFuel fuel id) = v id
  | 0, _ => rfl
  | fuel + 1, id => by
      dsimp only [UnionFind.rootFuel]
      split_ifs with h hp
      · rfl
      · exact (rootFuel_sound uf v hc fuel (uf.parent[id]'h)).trans (hc id h)
      · rfl

theorem root_sound {Val : Type*} {uf : UnionFind} {v : EClassId → Val}
    (hc : ConsistentUF uf v) (id : EClassId) :
    v (uf.root id) = v id :=
  rootFuel_sound uf v hc uf.parent.size id

theorem consistentUF_add {Val : Type*} {uf : UnionFind} {v : EClassId → Val}
    (hc : ConsistentUF uf v) :
    ConsistentUF uf.add.1 v := by
  intro id h
  dsimp only [UnionFind.add] at h ⊢
  rw [Array.size_push] at h
  by_cases hlt : id < uf.parent.size
  · rw [Array.getElem_push_lt hlt]
    exact hc id hlt
  · have heq : id = uf.parent.size := Nat.le_antisymm (Nat.lt_succ_iff.mp h) (Nat.not_lt.mp hlt)
    subst heq
    rw [Array.getElem_push_eq]

theorem consistentUF_merge {Val : Type*} {uf : UnionFind} {v : EClassId → Val}
    (hc : ConsistentUF uf v) {a b : EClassId} (hab : v a = v b) :
    ConsistentUF (uf.merge a b) v := by
  dsimp only [UnionFind.merge]
  split_ifs with hr hrb
  · exact hc
  · intro id h
    rw [Array.size_set] at h
    by_cases hid : id = uf.root b
    · subst hid
      rw [Array.getElem_set_self]
      calc
        v (uf.root a) = v a := root_sound hc a
        _ = v b := hab
        _ = v (uf.root b) := (root_sound hc b).symm
    · rw [Array.getElem_set_ne hrb h (Ne.symm hid)]
      exact hc id h
  · exact hc

/-- Hashconsed-style E-Graph pairing a `UnionFind` forest with recorded `(eNode, classId)` entries. -/
structure EGraph (Op : Type) where
  uf : UnionFind := UnionFind.empty
  nodes : List (Op × EClassId) := []
deriving Repr, Inhabited

/-- Empty E-Graph. -/
def EGraph.empty (Op : Type) : EGraph Op := ⟨UnionFind.empty, []⟩

/-- Semantic consistency invariant: `UnionFind` preserves `v` and every e-node
denotes its recorded e-class value under `v`. -/
def ConsistentEGraph {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    (eg : EGraph Op) (v : EClassId → Val) : Prop :=
  ConsistentUF eg.uf v ∧ ∀ pair ∈ eg.nodes, NodeSem.evalNode v pair.1 = v pair.2

theorem consistentEGraph_empty {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    (v : EClassId → Val) : ConsistentEGraph (EGraph.empty Op) v :=
  ⟨consistentUF_empty v, fun _ h => nomatch h⟩

/-- Replace all child class IDs of `n` with their canonical union-find roots. -/
def EGraph.canonicalize {Op : Type} [NodeOps Op]
    (eg : EGraph Op) (n : Op) : Op :=
  NodeOps.mapChildren eg.uf.root n

theorem canonicalize_sound {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v) (n : Op) :
    NodeSem.evalNode v (eg.canonicalize n) = NodeSem.evalNode v n := by
  dsimp only [EGraph.canonicalize]
  rw [NodeSem.evalNode_mapChildren]
  exact NodeSem.evalNode_congr fun c _ => root_sound hc.1 c

/-- Look up an e-node modulo current union-find canonicalization. -/
def EGraph.lookup {Op : Type} [NodeOps Op] [DecidableEq Op]
    (eg : EGraph Op) (n : Op) : Option EClassId :=
  let nc := eg.canonicalize n
  match eg.nodes.find? (fun pair => eg.canonicalize pair.1 == nc) with
  | some (_, id) => some (eg.uf.root id)
  | none => none

theorem lookup_sound {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val] [DecidableEq Op]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v)
    {n : Op} {id : EClassId} (h : eg.lookup n = some id) :
    NodeSem.evalNode v n = v id := by
  dsimp only [EGraph.lookup] at h
  cases hFind : eg.nodes.find? (fun pair => eg.canonicalize pair.1 == eg.canonicalize n) with
  | none => simp [hFind] at h
  | some pair =>
      simp [hFind] at h
      subst h
      have hMem : pair ∈ eg.nodes := List.mem_of_find?_eq_some hFind
      have hEq : eg.canonicalize pair.1 = eg.canonicalize n := by
        simpa [beq_iff_eq] using List.find?_some hFind
      calc
        NodeSem.evalNode v n = NodeSem.evalNode v (eg.canonicalize n) :=
            (canonicalize_sound hc n).symm
        _ = NodeSem.evalNode v (eg.canonicalize pair.1) := by rw [hEq]
        _ = NodeSem.evalNode v pair.1 := canonicalize_sound hc pair.1
        _ = v pair.2 := hc.2 pair hMem
        _ = v (eg.uf.root pair.2) := (root_sound hc.1 pair.2).symm

/-- Hashconsed insertion: returns an existing equivalent class ID if present,
or allocates a new class ID for the canonicalized node. -/
def EGraph.addNode {Op : Type} [NodeOps Op] [DecidableEq Op]
    (eg : EGraph Op) (n : Op) : EGraph Op × EClassId :=
  let nc := eg.canonicalize n
  match eg.lookup nc with
  | some id => (eg, id)
  | none =>
      let (uf', id) := eg.uf.add
      ({ uf := uf', nodes := (nc, id) :: eg.nodes }, id)

theorem addNode_sound {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val] [DecidableEq Op]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v) (n : Op)
    (hFresh : eg.lookup (eg.canonicalize n) = none →
      NodeSem.evalNode v n = v eg.uf.parent.size) :
    ConsistentEGraph (eg.addNode n).1 v ∧ NodeSem.evalNode v n = v (eg.addNode n).2 := by
  dsimp only [EGraph.addNode]
  cases hLook : eg.lookup (eg.canonicalize n) with
  | some id =>
      refine ⟨hc, ?_⟩
      exact (canonicalize_sound hc n).symm.trans (lookup_sound hc hLook)
  | none =>
      have hDen := hFresh hLook
      refine ⟨⟨consistentUF_add hc.1, ?_⟩, hDen⟩
      intro pair hMem
      rcases List.mem_cons.mp hMem with rfl | hOld
      · exact (canonicalize_sound hc n).trans hDen
      · exact hc.2 pair hOld

/-- Merge two e-classes in `eg`. -/
def EGraph.merge {Op : Type} (eg : EGraph Op) (a b : EClassId) : EGraph Op :=
  { eg with uf := eg.uf.merge a b }

theorem merge_sound {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v)
    {a b : EClassId} (hab : v a = v b) :
    ConsistentEGraph (eg.merge a b) v :=
  ⟨consistentUF_merge hc.1 hab, hc.2⟩

/-- Congruence closure law: two recorded e-nodes with equal canonicalizations
must denote the same semantic value. -/
theorem congruence_eq {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v)
    {n₁ n₂ : Op} {id₁ id₂ : EClassId}
    (h₁ : (n₁, id₁) ∈ eg.nodes) (h₂ : (n₂, id₂) ∈ eg.nodes)
    (hCanon : eg.canonicalize n₁ = eg.canonicalize n₂) :
    v id₁ = v id₂ := by
  calc
    v id₁ = NodeSem.evalNode v n₁ := (hc.2 (n₁, id₁) h₁).symm
    _ = NodeSem.evalNode v (eg.canonicalize n₁) := (canonicalize_sound hc n₁).symm
    _ = NodeSem.evalNode v (eg.canonicalize n₂) := by rw [hCanon]
    _ = NodeSem.evalNode v n₂ := canonicalize_sound hc n₂
    _ = v id₂ := hc.2 (n₂, id₂) h₂

private def congruencePass {Op : Type} [DecidableEq Op]
    (canonFn : Op → Op) :
    List (Op × EClassId) → List (Op × EClassId) → EGraph Op → EGraph Op
  | [], _, acc => acc
  | (op, id) :: rest, seen, acc =>
      let cn := canonFn op
      match seen.find? (fun p => p.1 == cn) with
      | some (_, prevId) =>
          congruencePass canonFn rest seen (acc.merge id prevId)
      | none =>
          congruencePass canonFn rest ((cn, id) :: seen) acc

/-- Perform one full congruence-closure sweep over recorded nodes in `eg`. -/
def EGraph.congruenceStep {Op : Type} [NodeOps Op] [DecidableEq Op]
    (eg : EGraph Op) : EGraph Op :=
  congruencePass eg.canonicalize eg.nodes [] eg

private theorem congruencePass_sound {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    [DecidableEq Op]
    (canonFn : Op → Op) (v : EClassId → Val)
    (hCanonSound : ∀ n, NodeSem.evalNode v (canonFn n) = NodeSem.evalNode v n) :
    ∀ (todo : List (Op × EClassId)) (seen : List (Op × EClassId)) (acc : EGraph Op),
      ConsistentEGraph acc v →
      (∀ p ∈ todo, NodeSem.evalNode v p.1 = v p.2) →
      (∀ p ∈ seen, NodeSem.evalNode v p.1 = v p.2) →
      ConsistentEGraph (congruencePass canonFn todo seen acc) v
  | [], _, acc, hAcc, _, _ => hAcc
  | (op, id) :: rest, seen, acc, hAcc, hTodo, hSeen => by
      dsimp only [congruencePass]
      have hCur : NodeSem.evalNode v op = v id := hTodo (op, id) (by simp)
      have hCn : NodeSem.evalNode v (canonFn op) = v id := (hCanonSound op).trans hCur
      have hRest : ∀ p ∈ rest, NodeSem.evalNode v p.1 = v p.2 :=
        fun p hp => hTodo p (List.mem_cons_of_mem _ hp)
      cases hFind : seen.find? (fun p => p.1 == canonFn op) with
      | some prev =>
          have hPrevMem : prev ∈ seen := List.mem_of_find?_eq_some hFind
          have hPrevEq : prev.1 = canonFn op := by
            simpa [beq_iff_eq] using List.find?_some hFind
          have hIds : v id = v prev.2 := by
            calc
              v id = NodeSem.evalNode v (canonFn op) := hCn.symm
              _ = NodeSem.evalNode v prev.1 := by rw [hPrevEq]
              _ = v prev.2 := hSeen prev hPrevMem
          exact congruencePass_sound canonFn v hCanonSound rest seen
            (acc.merge id prev.2) (merge_sound hAcc hIds) hRest hSeen
      | none =>
          refine congruencePass_sound canonFn v hCanonSound rest ((canonFn op, id) :: seen)
            acc hAcc hRest ?_
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hOld
          · exact hCn
          · exact hSeen p hOld

theorem congruenceStep_sound {Op : Type} {Val : Type*} [NodeOps Op] [NodeSem Op Val]
    [DecidableEq Op]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v) :
    ConsistentEGraph eg.congruenceStep v :=
  congruencePass_sound eg.canonicalize v (canonicalize_sound hc) eg.nodes [] eg hc hc.2
    (fun _ h => nomatch h)

/-- Syntactic expression rebuilder for e-node type `Op` producing `Expr`. -/
class HasRebuild (Op : Type) (Expr : outParam Type) where
  rebuild : Op → (EClassId → Option (Expr × Nat)) → Option Expr

/-- Typeclass connecting an e-node `Op` and `Expr` to its semantic denotation `Val`
for verified extraction. -/
class Extractable (Op : Type) (Expr : Type) (Val : Type*)
    [NodeOps Op] [NodeSem Op Val] [HasRebuild Op Expr] where
  evalExpr : Expr → Val
  rebuild_sound : ∀ (v : EClassId → Val) (n : Op) (sub : EClassId → Option (Expr × Nat))
    (e : Expr),
    (∀ c ∈ NodeOps.children n, ∀ eSub cost, sub c = some (eSub, cost) → evalExpr eSub = v c) →
    HasRebuild.rebuild n sub = some e →
    evalExpr e = NodeSem.evalNode v n

private def bestCandidate {Expr : Type} : List (Expr × Nat) → Option (Expr × Nat)
  | [] => none
  | x :: xs =>
      match bestCandidate xs with
      | none => some x
      | some y => if x.2 ≤ y.2 then some x else some y

private theorem bestCandidate_mem {Expr : Type} :
    ∀ (xs : List (Expr × Nat)) {p : Expr × Nat}, bestCandidate xs = some p → p ∈ xs
  | [], _, h => by simp [bestCandidate] at h
  | x :: xs, p, h => by
      dsimp only [bestCandidate] at h
      cases hTail : bestCandidate xs with
      | none =>
          simp [hTail] at h
          subst h
          exact List.mem_cons_self
      | some y =>
          simp only [hTail] at h
          split_ifs at h with hle
          · cases h; exact List.mem_cons_self
          · cases h; exact List.mem_cons_of_mem _ (bestCandidate_mem xs hTail)

/-- Fuel-bounded minimum-cost extraction from equivalence class `eg.uf.root id`. -/
def EGraph.extractFuel {Op : Type} {Expr : Type}
    [NodeOps Op] [HasRebuild Op Expr]
    (eg : EGraph Op) : Nat → EClassId → Option (Expr × Nat)
  | 0, _ => none
  | fuel + 1, id =>
      let targetRoot := eg.uf.root id
      let candidates : List (Expr × Nat) := eg.nodes.filterMap fun (op, nid) =>
        if eg.uf.root nid == targetRoot then
          match HasRebuild.rebuild op (fun c => eg.extractFuel fuel c) with
          | none => none
          | some e =>
              let childrenCost := (NodeOps.children op).foldl
                (fun acc c => acc + ((eg.extractFuel fuel c).map Prod.snd).getD 0)
                0
              some (e, NodeOps.localCost op + childrenCost)
        else none
      bestCandidate candidates

theorem extractFuel_sound {Op : Type} {Expr : Type} {Val : Type*}
    [NodeOps Op] [NodeSem Op Val] [HasRebuild Op Expr] [Extractable Op Expr Val]
    {eg : EGraph Op} {v : EClassId → Val} (hc : ConsistentEGraph eg v) :
    ∀ (fuel : Nat) (id : EClassId) {e : Expr} {cost : Nat},
      eg.extractFuel fuel id = some (e, cost) →
      Extractable.evalExpr (Op := Op) (Val := Val) e = v id
  | 0, _, _, _, h => by simp [EGraph.extractFuel] at h
  | fuel + 1, id, e, cost, h => by
      dsimp only [EGraph.extractFuel] at h
      have hMem := bestCandidate_mem _ h
      rw [List.mem_filterMap] at hMem
      rcases hMem with ⟨⟨op, nid⟩, hNodeMem, hMap⟩
      dsimp only at hMap
      split_ifs at hMap with hRoot
      · have hRootEq : eg.uf.root nid = eg.uf.root id := beq_iff_eq.mp hRoot
        cases hReb : HasRebuild.rebuild op (fun c => eg.extractFuel fuel c) with
        | none => simp [hReb] at hMap
        | some e' =>
            simp only [hReb] at hMap
            have he : e' = e := by cases hMap; rfl
            subst he
            have hEval : Extractable.evalExpr (Op := Op) (Val := Val) e' =
                NodeSem.evalNode v op := by
              refine Extractable.rebuild_sound v op (fun c => eg.extractFuel fuel c) e' ?_ hReb
              intro c _ eSub costSub hSub
              exact extractFuel_sound hc fuel c hSub
            calc
              Extractable.evalExpr (Op := Op) (Val := Val) e' = NodeSem.evalNode v op := hEval
              _ = v nid := hc.2 (op, nid) hNodeMem
              _ = v (eg.uf.root nid) := (root_sound hc.1 nid).symm
              _ = v (eg.uf.root id) := by rw [hRootEq]
              _ = v id := root_sound hc.1 id

section OpAlgInstance

/-- E-node operator head for `OpAlgEGraph.OpAlgExpr`. -/
inductive OpAlgENode where
  | zero : OpAlgENode
  | one : OpAlgENode
  | proj : OpAlgENode
  | var : Nat → OpAlgENode
  | neg : EClassId → OpAlgENode
  | add : EClassId → EClassId → OpAlgENode
  | sub : EClassId → EClassId → OpAlgENode
  | mul : EClassId → EClassId → OpAlgENode
  | comm : EClassId → EClassId → OpAlgENode
  | anticomm : EClassId → EClassId → OpAlgENode
deriving DecidableEq, Repr, Inhabited

def opAlgChildren : OpAlgENode → List EClassId
  | .zero | .one | .proj | .var _ => []
  | .neg a => [a]
  | .add a b | .sub a b | .mul a b | .comm a b | .anticomm a b => [a, b]

def opAlgMapChildren (f : EClassId → EClassId) : OpAlgENode → OpAlgENode
  | .zero => .zero
  | .one => .one
  | .proj => .proj
  | .var k => .var k
  | .neg a => .neg (f a)
  | .add a b => .add (f a) (f b)
  | .sub a b => .sub (f a) (f b)
  | .mul a b => .mul (f a) (f b)
  | .comm a b => .comm (f a) (f b)
  | .anticomm a b => .anticomm (f a) (f b)

def opAlgEvalNode {R : Type*} [Ring R] (P : R) (env : Nat → R)
    (v : EClassId → R) : OpAlgENode → R
  | .zero => 0
  | .one => 1
  | .proj => P
  | .var k => env k
  | .neg a => -(v a)
  | .add a b => v a + v b
  | .sub a b => v a - v b
  | .mul a b => v a * v b
  | .comm a b => v a * v b - v b * v a
  | .anticomm a b => v a * v b + v b * v a

def opAlgCost : OpAlgENode → Nat
  | .zero | .one | .proj | .var _ => 1
  | .neg _ => 1
  | .add _ _ | .sub _ _ => 2
  | .mul _ _ => 3
  | .comm _ _ | .anticomm _ _ => 5

instance : NodeOps OpAlgENode where
  children := opAlgChildren
  mapChildren := opAlgMapChildren
  localCost := opAlgCost
  mapChildren_id n := by cases n <;> rfl
  mapChildren_comp f g n := by cases n <;> rfl

@[instance_reducible]
def opAlgNodeSem {R : Type*} [Ring R] (P : R) (env : Nat → R) :
    NodeSem OpAlgENode R where
  evalNode := opAlgEvalNode P env
  evalNode_congr {v₁ v₂ n} h := by
    cases n with
    | zero | one | proj | var _ => rfl
    | neg a =>
        simp only [opAlgEvalNode, NodeOps.children, opAlgChildren, List.mem_singleton] at h ⊢
        rw [h a rfl]
    | add a b | sub a b | mul a b | comm a b | anticomm a b =>
        simp only [opAlgEvalNode, NodeOps.children, opAlgChildren, List.mem_cons,
          List.not_mem_nil, or_false] at h ⊢
        rw [h a (Or.inl rfl), h b (Or.inr rfl)]
  evalNode_mapChildren v f n := by
    cases n <;> rfl

def opAlgRebuild (n : OpAlgENode)
    (sub : EClassId → Option (OpAlgExpr × Nat)) : Option OpAlgExpr :=
  match n with
  | .zero => some .zero
  | .one => some .one
  | .proj => some .proj
  | .var k => some (.var k)
  | .neg a => do let (ea, _) ← sub a; pure (.neg ea)
  | .add a b => do let (ea, _) ← sub a; let (eb, _) ← sub b; pure (.add ea eb)
  | .sub a b => do let (ea, _) ← sub a; let (eb, _) ← sub b; pure (.sub ea eb)
  | .mul a b => do let (ea, _) ← sub a; let (eb, _) ← sub b; pure (.mul ea eb)
  | .comm a b => do let (ea, _) ← sub a; let (eb, _) ← sub b; pure (.comm ea eb)
  | .anticomm a b => do let (ea, _) ← sub a; let (eb, _) ← sub b; pure (.anticomm ea eb)

instance : HasRebuild OpAlgENode OpAlgExpr where
  rebuild := opAlgRebuild

@[instance_reducible]
def opAlgExtractable {R : Type*} [Ring R] (P : R) (env : Nat → R) :
    letI := opAlgNodeSem P env
    Extractable (Op := OpAlgENode) (Expr := OpAlgExpr) (Val := R) :=
  letI := opAlgNodeSem P env
  { evalExpr := OpAlgEGraph.eval P env
    rebuild_sound := fun v n sub e hSub hReb => by
      cases n with
      | zero | one | proj | var _ =>
          simp only [HasRebuild.rebuild, opAlgRebuild] at hReb
          cases hReb
          rfl
      | neg a =>
          simp only [HasRebuild.rebuild, opAlgRebuild, Option.bind_eq_bind] at hReb
          cases ha : sub a with
          | none => simp [ha] at hReb
          | some pa =>
              simp [ha] at hReb
              subst hReb
              have hA := hSub a (by simp [NodeOps.children, opAlgChildren]) pa.1 pa.2 ha
              dsimp only [OpAlgEGraph.eval, NodeSem.evalNode, opAlgNodeSem, opAlgEvalNode]
              rw [hA]
      | add a b | sub a b | mul a b | comm a b | anticomm a b =>
          simp only [HasRebuild.rebuild, opAlgRebuild, Option.bind_eq_bind] at hReb
          cases ha : sub a with
          | none => simp [ha] at hReb
          | some pa =>
              simp only [ha] at hReb
              cases hb : sub b with
              | none => simp [hb] at hReb
              | some pb =>
                  simp only [hb] at hReb
                  cases hReb
                  have hA := hSub a (by simp [NodeOps.children, opAlgChildren]) pa.1 pa.2 ha
                  have hB := hSub b (by simp [NodeOps.children, opAlgChildren]) pb.1 pb.2 hb
                  dsimp only [OpAlgEGraph.eval, NodeSem.evalNode, opAlgNodeSem, opAlgEvalNode]
                  rw [hA, hB] }

/-- Constructive noncommutative extraction showcase: inserting `P` and `P * P`
into an `EGraph OpAlgENode`, merging via `P * P = P`, saturating one
congruence step, and extracting gives `.proj` (cost 1 < cost 5) whose ring
denotation equals `P * P` for every `[Ring R]`. -/
def peirceSqOptEGraph : EGraph OpAlgENode :=
  let eg0 := EGraph.empty OpAlgENode
  let (eg1, idP) := eg0.addNode .proj
  let (eg2, idPP) := eg1.addNode (.mul idP idP)
  let eg3 := eg2.merge idPP idP
  eg3.congruenceStep

theorem peirceSqOptEGraph_extracts_proj_and_sound {R : Type*} [Ring R] {P : R}
    (hP : P * P = P) (env : Nat → R) :
    peirceSqOptEGraph.extractFuel 4 1 = some (.proj, 1) ∧
      OpAlgEGraph.eval P env .proj = P * P := by
  have hExt : peirceSqOptEGraph.extractFuel 4 1 = some (.proj, 1) := rfl
  exact ⟨hExt, hP.symm⟩

theorem peirceSqOptEGraph_sound_generic {R : Type*} [Ring R] {P : R}
    (hP : P * P = P) (env : Nat → R) {e : OpAlgExpr} {cost : Nat}
    (h : peirceSqOptEGraph.extractFuel 4 1 = some (e, cost)) :
    OpAlgEGraph.eval P env e = P * P := by
  let _instSem : NodeSem OpAlgENode R := opAlgNodeSem P env
  let _instExt : Extractable OpAlgENode OpAlgExpr R := opAlgExtractable P env
  let v : EClassId → R
    | 0 => P
    | 1 => P * P
    | _ => 0
  have h0 : ConsistentEGraph (EGraph.empty OpAlgENode) v :=
    consistentEGraph_empty v
  have h1 := addNode_sound (eg := EGraph.empty OpAlgENode) (v := v) h0 .proj (fun _ => rfl)
  have h2 := addNode_sound (eg := (EGraph.empty OpAlgENode).addNode .proj |>.1) (v := v)
    h1.1 (.mul 0 0) (fun _ => rfl)
  have h3 : ConsistentEGraph
      (((EGraph.empty OpAlgENode).addNode .proj |>.1.addNode (.mul 0 0) |>.1).merge 1 0) v :=
    merge_sound h2.1 hP
  have h4 := congruenceStep_sound h3
  have hSound := extractFuel_sound (Val := R) h4 4 1 h
  change OpAlgEGraph.eval P env e = v 1 at hSound
  simpa [v] using hSound

end OpAlgInstance

end InfoGeometry.Algebra.VerifiedEGraphCore
