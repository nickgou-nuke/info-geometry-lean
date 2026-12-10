/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Lean

/-!
# Directed, edge-labeled 1-WL refinement

This module proves isomorphism invariance for a structural 1-WL refinement on
finite-list presentations of directed, vertex-labeled, edge-labeled graphs.
The graph record does not itself require incoming/outgoing adjacency lists to
be mutually consistent. This is an abstract graph model, not an exporter for
Lean `InfoTree` or `Expr` values.

The invariant is one-way: isomorphic graphs have equal WL color multisets.
No converse is asserted; 1-WL is not a complete graph-isomorphism test.
The compressor theorem below applies to any deterministic compressor and
does not establish collision-freedom for a cryptographic hash.
-/

namespace DAG.DirectedLabeledWL

universe u v w

inductive Perm {α : Type u} : List α → List α → Prop where
  | nil : Perm [] []
  | cons (x : α) {xs ys : List α} : Perm xs ys → Perm (x :: xs) (x :: ys)
  | swap (x y : α) (xs : List α) : Perm (y :: x :: xs) (x :: y :: xs)
  | trans {xs ys zs : List α} : Perm xs ys → Perm ys zs → Perm xs zs

theorem Perm.refl {α : Type u} : ∀ xs : List α, Perm xs xs
  | [] => .nil
  | x :: xs => .cons x (Perm.refl xs)

theorem Perm.symm {α : Type u} {xs ys : List α} (h : Perm xs ys) : Perm ys xs := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y xs => exact .swap y x xs
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁

theorem Perm.map {α : Type u} {β : Type v} (f : α → β) {xs ys : List α}
    (h : Perm xs ys) : Perm (xs.map f) (ys.map f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons (f x) ih
  | swap x y xs => exact .swap (f x) (f y) (xs.map f)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Perm.mem_iff {α : Type u} {xs ys : List α} (h : Perm xs ys) (a : α) :
    a ∈ xs ↔ a ∈ ys := by
  induction h with
  | nil => exact Iff.rfl
  | cons x _ ih => simp only [List.mem_cons, ih]
  | swap x y xs =>
      simp only [List.mem_cons]
      exact ⟨fun hmem => hmem.elim (fun h1 => Or.inr (Or.inl h1)) (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inr h2))),
             fun hmem => hmem.elim (fun h1 => Or.inr (Or.inl h1)) (fun h1 => h1.elim Or.inl (fun h2 => Or.inr (Or.inr h2)))⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem list_map_congr {α : Type u} {β : Type v} {f g : α → β}
    (h : ∀ x, f x = g x) : ∀ xs : List α, xs.map f = xs.map g
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, h x, list_map_congr h xs]

theorem list_map_map {α : Type u} {β : Type v} {γ : Type w}
    (g : β → γ) (f : α → β) :
    ∀ xs : List α, (xs.map f).map g = xs.map (fun x => g (f x))
  | [] => rfl
  | x :: xs => congrArg (g (f x) :: ·) (list_map_map g f xs)

def Multiset (α : Type u) : Type u := Quot (@Perm α)

def Multiset.ofList {α : Type u} (xs : List α) : Multiset α := Quot.mk _ xs

theorem Multiset.ofList_eq_of_perm {α : Type u} {xs ys : List α}
    (h : Perm xs ys) : Multiset.ofList xs = Multiset.ofList ys := Quot.sound h

def Multiset.map {α : Type u} {β : Type v} (f : α → β) (m : Multiset α) :
    Multiset β :=
  Quot.lift (fun xs => Multiset.ofList (xs.map f))
    (fun _ _ h => Multiset.ofList_eq_of_perm (Perm.map f h)) m

theorem Multiset.ofList_map_perm_congr {α : Type u} {β : Type v} {γ : Type w}
    {xs : List α} {ys : List β} (φ : α → β) (f : α → γ) (g : β → γ)
    (hperm : Perm ys (xs.map φ)) (hfg : ∀ x, g (φ x) = f x) :
    Multiset.ofList (ys.map g) = Multiset.ofList (xs.map f) := by
  have hp := Multiset.ofList_eq_of_perm (Perm.map g hperm)
  rw [hp, list_map_map g φ xs, list_map_congr hfg xs]

structure LabeledDigraph (V : Type u) (L : Type v) (R : Type w) where
  vertices : List V
  vertexLabel : V → L
  outEdges : V → List (R × V)
  inEdges : V → List (R × V)

instance instInhabitedLabeledDigraph (V : Type u) (L : Type v) (R : Type w) [Inhabited L] : Inhabited (LabeledDigraph V L R) :=
  ⟨⟨[], fun _ => default, fun _ => [], fun _ => []⟩⟩

structure GraphIso {V₁ : Type u} {V₂ : Type u} {L : Type v} {R : Type w}
    (G₁ : LabeledDigraph V₁ L R) (G₂ : LabeledDigraph V₂ L R) where
  toFun : V₁ → V₂
  invFun : V₂ → V₁
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_label : ∀ x, G₂.vertexLabel (toFun x) = G₁.vertexLabel x
  map_out : ∀ x,
    Perm (G₂.outEdges (toFun x)) ((G₁.outEdges x).map fun e => (e.1, toFun e.2))
  map_in : ∀ x,
    Perm (G₂.inEdges (toFun x)) ((G₁.inEdges x).map fun e => (e.1, toFun e.2))
  map_vertices : Perm G₂.vertices (G₁.vertices.map toFun)

private theorem list_map_prod_id {α : Type u} {β : Type v} :
    ∀ xs : List (α × β), (xs.map fun e => (e.1, id e.2)) = xs
  | [] => rfl
  | _ :: xs => congrArg _ (list_map_prod_id xs)

private theorem list_map_id_self {α : Type u} :
    ∀ xs : List α, (xs.map (id : α → α)) = xs
  | [] => rfl
  | _ :: xs => congrArg _ (list_map_id_self xs)

def GraphIso.refl {V : Type u} {L : Type v} {R : Type w}
    (G : LabeledDigraph V L R) : GraphIso G G where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_label _ := rfl
  map_out x := by
    rw [list_map_prod_id]
    exact Perm.refl _
  map_in x := by
    rw [list_map_prod_id]
    exact Perm.refl _
  map_vertices := by
    rw [list_map_id_self]
    exact Perm.refl _

instance instInhabitedGraphIso (V : Type u) (L : Type v) (R : Type w) [Inhabited L] : Inhabited (GraphIso (default : LabeledDigraph V L R) (default : LabeledDigraph V L R)) :=
  ⟨GraphIso.refl default⟩

infix:25 " ≃ᵍ " => GraphIso

def WLColor (L : Type v) (R : Type w) : Nat → Type (max v w)
  | 0 => ULift.{w} L
  | h + 1 => WLColor L R h ×
      Multiset (R × WLColor L R h) × Multiset (R × WLColor L R h)

def wlColor {V : Type u} {L : Type v} {R : Type w}
    (G : LabeledDigraph V L R) : (h : Nat) → V → WLColor L R h
  | 0, x => ⟨G.vertexLabel x⟩
  | h + 1, x =>
      (wlColor G h x,
       Multiset.ofList ((G.outEdges x).map fun e => (e.1, wlColor G h e.2)),
       Multiset.ofList ((G.inEdges x).map fun e => (e.1, wlColor G h e.2)))

def wlGraphMultiset {V : Type u} {L : Type v} {R : Type w}
    (G : LabeledDigraph V L R) (h : Nat) : Multiset (WLColor L R h) :=
  Multiset.ofList (G.vertices.map (wlColor G h))

theorem wlColor_iso_equivariant {V₁ : Type u} {V₂ : Type u}
    {L : Type v} {R : Type w} {G₁ : LabeledDigraph V₁ L R}
    {G₂ : LabeledDigraph V₂ L R} (φ : GraphIso G₁ G₂) :
    ∀ h x, wlColor G₂ h (φ.toFun x) = wlColor G₁ h x
  | 0, x => congrArg ULift.up (φ.map_label x)
  | h + 1, x => by
      have ih : ∀ y, wlColor G₂ h (φ.toFun y) = wlColor G₁ h y :=
        wlColor_iso_equivariant φ h
      have hout :
          Multiset.ofList ((G₂.outEdges (φ.toFun x)).map fun e =>
            (e.1, wlColor G₂ h e.2)) =
          Multiset.ofList ((G₁.outEdges x).map fun e =>
            (e.1, wlColor G₁ h e.2)) :=
        Multiset.ofList_map_perm_congr
          (fun e : R × V₁ => (e.1, φ.toFun e.2))
          (fun e => (e.1, wlColor G₁ h e.2))
          (fun e => (e.1, wlColor G₂ h e.2)) (φ.map_out x)
          (fun e => congrArg (Prod.mk e.1) (ih e.2))
      have hin :
          Multiset.ofList ((G₂.inEdges (φ.toFun x)).map fun e =>
            (e.1, wlColor G₂ h e.2)) =
          Multiset.ofList ((G₁.inEdges x).map fun e =>
            (e.1, wlColor G₁ h e.2)) :=
        Multiset.ofList_map_perm_congr
          (fun e : R × V₁ => (e.1, φ.toFun e.2))
          (fun e => (e.1, wlColor G₁ h e.2))
          (fun e => (e.1, wlColor G₂ h e.2)) (φ.map_in x)
          (fun e => congrArg (Prod.mk e.1) (ih e.2))
      dsimp only [wlColor]
      rw [ih x, hout, hin]

theorem wlGraphMultiset_iso_invariant {V₁ : Type u} {V₂ : Type u}
    {L : Type v} {R : Type w} {G₁ : LabeledDigraph V₁ L R}
    {G₂ : LabeledDigraph V₂ L R} (φ : GraphIso G₁ G₂) (h : Nat) :
    wlGraphMultiset G₂ h = wlGraphMultiset G₁ h :=
  Multiset.ofList_map_perm_congr φ.toFun (wlColor G₁ h) (wlColor G₂ h)
    φ.map_vertices (wlColor_iso_equivariant φ h)

structure WLCompressor (L : Type v) (R : Type w) (C : Type u) where
  encodeBase : L → C
  compress : C → Multiset (R × C) → Multiset (R × C) → C

instance instInhabitedWLCompressor (L : Type v) (R : Type w) (C : Type u) [Inhabited C] : Inhabited (WLCompressor L R C) :=
  ⟨⟨fun _ => default, fun c _ _ => c⟩⟩

def wlHashColor {V : Type u} {L : Type v} {R : Type w} {C : Type u}
    (comp : WLCompressor L R C) (G : LabeledDigraph V L R) :
    (h : Nat) → V → C
  | 0, x => comp.encodeBase (G.vertexLabel x)
  | h + 1, x =>
      comp.compress (wlHashColor comp G h x)
        (Multiset.ofList ((G.outEdges x).map fun e =>
          (e.1, wlHashColor comp G h e.2)))
        (Multiset.ofList ((G.inEdges x).map fun e =>
          (e.1, wlHashColor comp G h e.2)))

theorem wlHashColor_iso_equivariant {V₁ : Type u} {V₂ : Type u}
    {L : Type v} {R : Type w} {C : Type u}
    (comp : WLCompressor L R C) {G₁ : LabeledDigraph V₁ L R}
    {G₂ : LabeledDigraph V₂ L R} (φ : GraphIso G₁ G₂) :
    ∀ h x, wlHashColor comp G₂ h (φ.toFun x) = wlHashColor comp G₁ h x
  | 0, x => congrArg comp.encodeBase (φ.map_label x)
  | h + 1, x => by
      have ih : ∀ y, wlHashColor comp G₂ h (φ.toFun y) = wlHashColor comp G₁ h y :=
        wlHashColor_iso_equivariant comp φ h
      have hout := Multiset.ofList_map_perm_congr
        (fun e : R × V₁ => (e.1, φ.toFun e.2))
        (fun e => (e.1, wlHashColor comp G₁ h e.2))
        (fun e => (e.1, wlHashColor comp G₂ h e.2)) (φ.map_out x)
        (fun e => congrArg (Prod.mk e.1) (ih e.2))
      have hin := Multiset.ofList_map_perm_congr
        (fun e : R × V₁ => (e.1, φ.toFun e.2))
        (fun e => (e.1, wlHashColor comp G₁ h e.2))
        (fun e => (e.1, wlHashColor comp G₂ h e.2)) (φ.map_in x)
        (fun e => congrArg (Prod.mk e.1) (ih e.2))
      simp only [wlHashColor, ih x, hout, hin]

end DAG.DirectedLabeledWL
