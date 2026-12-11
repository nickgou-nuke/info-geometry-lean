/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Sheaves.SheafOfFunctions
import SelfReference.AgentMemoryTopology
import SelfReference.AgentSymmetryTopology

set_option autoImplicit false

/-!
# Local-to-global task proofs on agent state spaces

For a task predicate on agent states, the fiber over a state is its actual
proof type. Mathlib's dependent-function sheaf gives the canonical presheaf of
local proof sections on the reachability topology. Its sheaf condition says
compatible local proofs glue uniquely; the section-existence theorem identifies
exactly which open regions support such sections.
-/

namespace SelfReference.AgentTaskSheaf

open CategoryTheory TopologicalSpace Opposite
open SelfReference.AgentMemoryTopology
open SelfReference.AgentSymmetryTopology
open SelfReference.AgentTraceCategory

universe u

variable (A : Agent.{u})

local instance agentReachabilityTopology : TopologicalSpace A.State :=
  reachabilityTopology A

/-- The presheaf assigning to each open set the dependent sections of the
existing Curry--Howard task functor. Restrictions are the canonical function
restrictions from Mathlib. -/
noncomputable def taskProofPresheaf (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1) :
    TopCat.Presheaf (Type u) (TopCat.of A.State) :=
  TopCat.presheafToTypes (TopCat.of A.State)
    (fun s => (taskFunctor A Task preserves).obj s)

/-- Local proofs of any state predicate satisfy unique gluing over arbitrary
open covers of the reachability topology. This is the actual Mathlib sheaf
condition for the agent-specific presheaf. -/
theorem taskProofPresheaf_isSheaf (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1) :
    (taskProofPresheaf A Task preserves).IsSheaf := by
  exact TopCat.Presheaf.toTypes_isSheaf (TopCat.of A.State)
    (fun s => (taskFunctor A Task preserves).obj s)

/-- A local task-proof section over an open exists exactly when every state in
that open satisfies the task. -/
theorem taskProofPresheaf_section_nonempty_iff (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    Nonempty ((taskProofPresheaf A Task preserves).obj (op U)) ↔
      ∀ s : A.State, s ∈ (U : Set A.State) → Task s := by
  rw [taskProofPresheaf, TopCat.presheafToTypes_obj]
  change Nonempty (∀ s : U, PLift (Task s)) ↔ _
  constructor
  · rintro ⟨localSection⟩ s hs
    exact (localSection ⟨s, hs⟩).down
  · intro h
    exact ⟨fun s => PLift.up (h s.1 s.2)⟩

/-- The global sections of the agent task sheaf are precisely proofs of the
task for every agent state. -/
theorem taskProofPresheaf_globalSections_nonempty_iff
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1) :
    Nonempty ((taskProofPresheaf A Task preserves).obj (op ⊤)) ↔
      ∀ s : A.State, Task s := by
  rw [taskProofPresheaf_section_nonempty_iff A Task preserves]
  simp

/-- A transition-preserved task has a local section on the least open
neighborhood of `s` exactly when it holds at `s`. The forward implication
uses the reflexive trace; the reverse implication transports the proof along
every finite execution trace from `s`. -/
theorem taskProofPresheaf_reachableCone_nonempty_iff
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (s : A.State) :
    Nonempty ((taskProofPresheaf A Task preserves).obj
      (op ⟨reachableCone A s, isOpen_reachableCone A s⟩)) ↔ Task s := by
  let U : TopologicalSpace.Opens (TopCat.of A.State) :=
    ⟨reachableCone A s, isOpen_reachableCone A s⟩
  rw [taskProofPresheaf_section_nonempty_iff A Task preserves U]
  constructor
  · intro h
    exact h s (traceReachable_refl A s)
  · intro hs t ht
    change TraceReachable A s t at ht
    rcases ht with ⟨xs, hxs⟩
    rw [← hxs]
    exact SelfReference.AgentTraceCategory.task_preserved_by_trace
      A Task preserves s xs hs

/-- Pull an open set back along the homeomorphism induced by a group
symmetry of the agent's reachability space. -/
noncomputable def stateSymmetryPreimageOpen
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    TopologicalSpace.Opens (TopCat.of A.State) :=
  ⟨(stateSymmetryHomeomorph A g step_equivariant) ⁻¹' (U : Set A.State),
    (U.2).preimage
      (stateSymmetryHomeomorph A g step_equivariant).continuous_toFun⟩

/-- Mathlib's canonical order isomorphism on opens induced by a state
symmetry. The inverse homeomorphism in `opensCongr` makes its forward map
agree with `stateSymmetryPreimageOpen`. -/
noncomputable def stateSymmetryOpensOrderIso
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1) :
    TopologicalSpace.Opens (TopCat.of A.State) ≃o
      TopologicalSpace.Opens (TopCat.of A.State) :=
  (stateSymmetryHomeomorph A g step_equivariant).symm.opensCongr

/-- The opens order isomorphism is exactly pullback by the state symmetry. -/
theorem stateSymmetryOpensOrderIso_apply
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    stateSymmetryOpensOrderIso A g step_equivariant U =
      stateSymmetryPreimageOpen A g step_equivariant U := by
  ext s
  simp [stateSymmetryOpensOrderIso, stateSymmetryPreimageOpen,
    stateSymmetryHomeomorph_apply]

/-- Inverse image preserves inclusion of open sets. -/
theorem stateSymmetryPreimageOpen_mono
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    {U W : TopologicalSpace.Opens (TopCat.of A.State)}
    (hWU : W ≤ U) :
    stateSymmetryPreimageOpen A g step_equivariant W ≤
      stateSymmetryPreimageOpen A g step_equivariant U := by
  intro s hs
  exact hWU hs

/-- Pulling opens back by a product of state symmetries agrees with the
successive pullbacks. The order follows the left action convention:
`(g * h) • s = g • (h • s)`. -/
theorem stateSymmetryPreimageOpen_mul
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g h : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    stateSymmetryPreimageOpen A (g * h) step_equivariant U =
      stateSymmetryPreimageOpen A h step_equivariant
        (stateSymmetryPreimageOpen A g step_equivariant U) := by
  ext s
  change (g * h) • s ∈ (U : Set A.State) ↔
    h • s ∈ (stateSymmetryHomeomorph A g step_equivariant) ⁻¹'
      (U : Set A.State)
  simp [mul_smul]

/-- The identity symmetry leaves every open set unchanged under pullback. -/
@[simp] theorem stateSymmetryPreimageOpen_one
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    stateSymmetryPreimageOpen A (1 : G) step_equivariant U = U := by
  ext s
  simp [stateSymmetryPreimageOpen, stateSymmetryHomeomorph_apply]

/-- The opens order isomorphisms compose with the same left-action order as
the underlying state symmetries. -/
theorem stateSymmetryOpensOrderIso_mul
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g h : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    stateSymmetryOpensOrderIso A (g * h) step_equivariant U =
      stateSymmetryOpensOrderIso A h step_equivariant
        (stateSymmetryOpensOrderIso A g step_equivariant U) := by
  rw [stateSymmetryOpensOrderIso_apply, stateSymmetryOpensOrderIso_apply,
    stateSymmetryOpensOrderIso_apply, stateSymmetryPreimageOpen_mul]

/-- The identity state symmetry induces the identity order isomorphism on
the opens of the reachability topology. -/
@[simp] theorem stateSymmetryOpensOrderIso_one
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    stateSymmetryOpensOrderIso A (1 : G) step_equivariant U = U := by
  rw [stateSymmetryOpensOrderIso_apply, stateSymmetryPreimageOpen_one]

/-- Symmetry identifies the actual local-section types over an open and its
inverse image. The fibers are proposition-valued, so the equivalence is
canonical up to proof irrelevance; it is stronger than merely comparing
whether either type is inhabited. -/
noncomputable def taskProofPresheaf_symmetry_sections_equiv
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (task_invariant : ∀ s, Task (g • s) ↔ Task s)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    (taskProofPresheaf A Task preserves).obj (op U) ≃
      (taskProofPresheaf A Task preserves).obj
        (op (stateSymmetryPreimageOpen A g step_equivariant U)) := by
  let V := stateSymmetryPreimageOpen A g step_equivariant U
  change (∀ s : U, PLift (Task s)) ≃ (∀ s : V, PLift (Task s))
  exact
    { toFun := fun f s =>
        let hp : Task (g • s.1) :=
          (f ⟨g • s.1, by
            change (stateSymmetryHomeomorph A g step_equivariant) s.1 ∈
              (U : Set A.State)
            exact s.2⟩).down
        PLift.up ((task_invariant s.1).mp hp)
      invFun := fun f s =>
        let hp : Task (g⁻¹ • s.1) :=
          (f ⟨g⁻¹ • s.1, by
            change (stateSymmetryHomeomorph A g step_equivariant)
              (g⁻¹ • s.1) ∈ (U : Set A.State)
            simpa [mul_smul] using s.2⟩).down
        PLift.up <| by
          simpa [mul_smul] using (task_invariant (g⁻¹ • s.1)).mpr hp
      left_inv := by
        intro f
        funext s
        exact Subsingleton.elim _ _
      right_inv := by
        intro f
        funext s
        exact Subsingleton.elim _ _ }

/-- The component equivalences commute with restriction to smaller opens.
Thus the symmetry acts on the presheaf coherently, not just on each section
type independently. -/
theorem taskProofPresheaf_symmetry_sections_restrict
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (task_invariant : ∀ s, Task (g • s) ↔ Task s)
    (U W : TopologicalSpace.Opens (TopCat.of A.State))
    (hWU : W ≤ U)
    (f : (taskProofPresheaf A Task preserves).obj (op U)) :
    taskProofPresheaf_symmetry_sections_equiv A Task preserves g
        step_equivariant task_invariant W
      ((taskProofPresheaf A Task preserves).map
        (Quiver.Hom.op (homOfLE hWU)) f) =
    (taskProofPresheaf A Task preserves).map
        (Quiver.Hom.op (homOfLE
          (stateSymmetryPreimageOpen_mono A g step_equivariant hWU)))
      (taskProofPresheaf_symmetry_sections_equiv A Task preserves g
        step_equivariant task_invariant U f) := by
  let VU := stateSymmetryPreimageOpen A g step_equivariant U
  let VW := stateSymmetryPreimageOpen A g step_equivariant W
  have hVW := stateSymmetryPreimageOpen_mono A g step_equivariant hWU
  let i : op U ⟶ op W := Quiver.Hom.op (homOfLE hWU)
  let j : op VU ⟶ op VW := Quiver.Hom.op (homOfLE hVW)
  let eU := taskProofPresheaf_symmetry_sections_equiv A Task preserves g
    step_equivariant task_invariant U
  let eW := taskProofPresheaf_symmetry_sections_equiv A Task preserves g
    step_equivariant task_invariant W
  change eW ((taskProofPresheaf A Task preserves).map i f) =
    (taskProofPresheaf A Task preserves).map j (eU f)
  funext x
  dsimp [eW, eU, taskProofPresheaf_symmetry_sections_equiv,
    taskProofPresheaf, TopCat.presheafToTypes, taskFunctor]
  exact Subsingleton.elim _ _

/-- In particular, symmetry preserves existence of local sections. -/
theorem taskProofPresheaf_symmetry_preimage_nonempty_iff
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (task_invariant : ∀ s, Task (g • s) ↔ Task s)
    (U : TopologicalSpace.Opens (TopCat.of A.State)) :
    Nonempty ((taskProofPresheaf A Task preserves).obj (op U)) ↔
      Nonempty ((taskProofPresheaf A Task preserves).obj
        (op (stateSymmetryPreimageOpen A g step_equivariant U))) := by
  let e := taskProofPresheaf_symmetry_sections_equiv A Task preserves g
    step_equivariant task_invariant U
  constructor
  · rintro ⟨f⟩
    exact ⟨e f⟩
  · rintro ⟨f⟩
    exact ⟨e.symm f⟩

/-- The order isomorphism on opens induces a functor on the opposite open-set
category, the site on which `TopCat.Presheaf` is defined. -/
noncomputable def stateSymmetryOpensFunctor
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1) :
    (TopologicalSpace.Opens (TopCat.of A.State))ᵒᵖ ⥤
      (TopologicalSpace.Opens (TopCat.of A.State))ᵒᵖ where
  obj U := op (stateSymmetryOpensOrderIso A g step_equivariant U.unop)
  map f := (homOfLE ((stateSymmetryOpensOrderIso A g step_equivariant).monotone
    (le_of_op_hom f))).op
  map_id := by
    intro U
    exact Subsingleton.elim _ _
  map_comp := by
    intro U V W f h
    exact Subsingleton.elim _ _

/-- The symmetry of local task proofs is a natural isomorphism of presheaves
over the induced automorphism of the open-set site. Its naturality is exactly
the previously proved restriction-compatibility law. -/
noncomputable def taskProofPresheaf_symmetry_natIso
    {G : Type*} [Group G] [MulAction G A.State] [MulAction G A.Input]
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (g : G)
    (step_equivariant : ∀ (g : G) (s : A.State) (i : A.Input),
      (A.step (g • s) (g • i)).1 = g • (A.step s i).1)
    (task_invariant : ∀ s, Task (g • s) ↔ Task s) :
    taskProofPresheaf A Task preserves ≅
      stateSymmetryOpensFunctor A g step_equivariant ⋙
        taskProofPresheaf A Task preserves := by
  refine NatIso.ofComponents
    (fun U => Equiv.toIso <| taskProofPresheaf_symmetry_sections_equiv
      A Task preserves g step_equivariant task_invariant U.unop) ?_
  intro U V f
  ext x
  change taskProofPresheaf_symmetry_sections_equiv A Task preserves g
      step_equivariant task_invariant V.unop
      ((taskProofPresheaf A Task preserves).map f x) =
    (taskProofPresheaf A Task preserves).map
      ((stateSymmetryOpensFunctor A g step_equivariant).map f)
      (taskProofPresheaf_symmetry_sections_equiv A Task preserves g
        step_equivariant task_invariant U.unop x)
  have hVU : V.unop ≤ U.unop := le_of_op_hom f
  have hf : f = (homOfLE hVU).op := Subsingleton.elim _ _
  rw [hf]
  have hVW := stateSymmetryPreimageOpen_mono A g step_equivariant hVU
  have hmap :
      (stateSymmetryOpensFunctor A g step_equivariant).map
          ((homOfLE hVU).op) = (homOfLE hVW).op :=
    Subsingleton.elim _ _
  rw [hmap]
  have h := taskProofPresheaf_symmetry_sections_restrict A Task preserves g
    step_equivariant task_invariant U.unop V.unop hVU x
  exact h

end SelfReference.AgentTaskSheaf
