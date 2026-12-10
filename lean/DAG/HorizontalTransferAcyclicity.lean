/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
set_option autoImplicit false

/-!
# A horizontal edge need not create a directed cycle

An added cross-lineage edge is compatible with acyclicity when it respects a
strict ranking already respected by the original edges. The edge can encode
transfer without making the directed graph cyclic.
-/

namespace DAG.HorizontalTransferAcyclicity

universe u

/-- A ranked base relation together with one additional transfer edge. -/
def withTransfer {V : Type u} (base : V → V → Prop) (source target : V) :
    V → V → Prop := fun x y => base x y ∨ (x = source ∧ y = target)

/-- If ordinary edges and a transfer edge both increase a rank, their union is
well-founded, hence admits no directed cycle. -/
theorem withTransfer_wellFounded {V : Type u} (rank : V → Nat)
    (base : V → V → Prop) (source target : V)
    (hbase : ∀ ⦃x y⦄, base x y → rank x < rank y)
    (htransfer : rank source < rank target) :
    WellFounded (withTransfer base source target) := by
  refine Subrelation.wf ?_ (InvImage.wf rank Nat.lt_wfRel.wf)
  intro x y hxy
  rcases hxy with hbase' | ⟨rfl, rfl⟩
  · exact hbase hbase'
  · exact htransfer

/-- Concrete cross-lineage edge `0 → 2` in the ranked three-vertex chain is
compatible with acyclicity, despite being an extra edge between lineages. -/
theorem chain_with_cross_edge_acyclic :
    WellFounded (withTransfer (fun x y : Fin 3 => x.val + 1 = y.val) 0 2) := by
  apply withTransfer_wellFounded (rank := fun x : Fin 3 => x.val)
    (base := fun x y : Fin 3 => x.val + 1 = y.val) 0 2
  · intro x y h
    omega
  · decide

end DAG.HorizontalTransferAcyclicity
