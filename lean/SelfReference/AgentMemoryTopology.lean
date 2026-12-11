/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import SelfReference.AgentCategory
import SelfReference.AgentTraceCategory
import DAG.LambdaReductionPreorder
import DAG.LambdaReductionAlexandrov
import InfoGeometry.Streaming.CausalMemory

set_option autoImplicit false

/-!
# Topology of agent state reachability

An agent's transition traces induce a preorder on its states.  The associated
Alexandrov topology has the forward-reachable sets as open sets.  Bounded trace
horizons then give an increasing diagram in `TopCat` whose union is exactly
the reachable part of state space. Applying Mathlib's singular-homology
functor to this diagram gives a genuine homology-valued persistence module.

This is the categorical/topological core for agent memory analysis. It does
not identify arbitrary embedding clouds with state spaces, nor claim that the
resulting module has been decomposed into barcode intervals. The filtration
and homology functor are defined here; barcode extraction is a separate
computation.

A separate Vietoris–Rips construction makes the upstream point-cloud input
explicit: a metric encoding and a finite set of memory vertices determine a
scale-indexed abstract simplicial complex. Its filtration is not identified
with the execution-horizon filtration. The face-poset nerve of each Rips
complex also gives a simplicial-homology persistence module. No equivalence to
a chosen geometric realization of the conventional Rips complex is asserted.
-/

namespace SelfReference.AgentMemoryTopology

open CategoryTheory
open SelfReference.AgentTraceCategory
open SelfReference.AgentCategory
open InfoGeometry.Canonical.LambdaCausalNetNegativeGrammarBridge
open InfoGeometry.Streaming.CausalMemory
open scoped NNReal

universe u v

namespace PointCloud

/-- Faces in the Vietoris–Rips complex of a finite memory point cloud. A face
is a nonempty finite set of available memory vertices whose encoded points
are pairwise at distance at most the chosen scale. The convention here uses
the cutoff `dist ≤ scale` (some references use twice the scale). -/
def memoryRipsFaces {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) : Set (Finset V) :=
  {σ | σ.Nonempty ∧ σ ⊆ vertices ∧
    ∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)}

/-- The `n`-vertex faces of a finite metric-memory Rips complex. This
cardinality-graded carrier is the combinatorial f-vector layer of the
filtration. -/
def memoryRipsFacesOfCardinality {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (n : ℕ) : Set (Finset V) :=
  {σ | σ ∈ memoryRipsFaces vertices encode scale ∧ σ.card = n}

/-- The native Mathlib abstract simplicial complex of a finite memory point
cloud at a fixed metric scale. -/
def memoryRipsComplex {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) :
    PreAbstractSimplicialComplex V where
  faces := memoryRipsFaces vertices encode scale
  isRelLowerSet_faces := by
    intro σ hσ
    change σ.Nonempty ∧ σ ⊆ vertices ∧
      (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)) at hσ
    rcases hσ with ⟨hne, hvertices, hdiameter⟩
    refine ⟨hne, ?_⟩
    intro τ hτσ hτ
    refine ⟨hτ, Finset.Subset.trans hτσ hvertices, ?_⟩
    intro x hx y hy
    exact hdiameter x (hτσ hx) y (hτσ hy)

/-- Increasing the distance cutoff only adds simplices. -/
theorem memoryRipsComplex_mono {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {r s : ℝ≥0} (hrs : r ≤ s) :
    memoryRipsComplex vertices encode r ≤ memoryRipsComplex vertices encode s := by
  intro σ hσ
  change σ.Nonempty ∧ σ ⊆ vertices ∧
    (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (r : ℝ)) at hσ
  refine ⟨hσ.1, hσ.2.1, ?_⟩
  intro x hx y hy
  exact (hσ.2.2 x hx y hy).trans (NNReal.coe_le_coe.mpr hrs)

/-- Adding memory vertices preserves every simplex already present at the
same metric scale. This is the order map underlying an incremental point-cloud
update; it does not assert that newly added vertices preserve homology. -/
theorem memoryRipsComplex_mono_vertices {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (scale : ℝ≥0)
    (hvertices : vertices ⊆ largerVertices) :
    memoryRipsComplex vertices encode scale ≤
      memoryRipsComplex largerVertices encode scale := by
  intro σ hσ
  change σ.Nonempty ∧ σ ⊆ vertices ∧
    (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)) at hσ
  exact ⟨hσ.1, Finset.Subset.trans hσ.2.1 hvertices, hσ.2.2⟩

/-- A pointwise `ε` perturbation of a finite metric encoding sends every Rips
simplex at scale `r` to a simplex at scale `r + 2ε`. The two error terms come
from moving the two endpoints of each edge; no finiteness assumption on the
ambient pseudometric space is needed. -/
theorem memoryRipsComplex_mono_encode_perturbation
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X)
    {r ε : ℝ≥0}
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    memoryRipsComplex vertices encode r ≤
      memoryRipsComplex vertices other (r + 2 * ε) := by
  intro σ hσ
  change σ.Nonempty ∧ σ ⊆ vertices ∧
    (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (r : ℝ)) at hσ
  refine ⟨hσ.1, hσ.2.1, ?_⟩
  intro x hx y hy
  have hxclose := hclose x (hσ.2.1 hx)
  have hyclose := hclose y (hσ.2.1 hy)
  have hxy := hσ.2.2 x hx y hy
  have hleft : dist (other x) (encode x) ≤ (ε : ℝ) := by
    simpa [dist_comm] using hxclose
  have hright : dist (encode y) (other y) ≤ (ε : ℝ) := hyclose
  have hmid := dist_triangle (encode x) (encode y) (other y)
  calc
    dist (other x) (other y) ≤
        dist (other x) (encode x) + dist (encode x) (other y) := dist_triangle _ _ _
    _ ≤ dist (other x) (encode x) +
        (dist (encode x) (encode y) + dist (encode y) (other y)) :=
          add_le_add_right hmid (dist (other x) (encode x))
    _ ≤ (ε : ℝ) + ((r : ℝ) + (ε : ℝ)) := by gcongr
    _ = ((r + 2 * ε : ℝ≥0) : ℝ) := by norm_num [NNReal.coe_add, NNReal.coe_mul]; ring

/-- New Rips faces that contain the inserted vertex. This is the coface part
of the insertion decomposition; it is not itself a simplicial complex because
it need not be closed under taking nonempty subsets. -/
def memoryRipsVertexCofaces {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) : Set (Finset V) :=
  {σ | σ.Nonempty ∧ σ ⊆ insert v vertices ∧
    (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)) ∧
    v ∈ σ}

/-- Faces in the link of a fresh vertex: old Rips faces whose union with
the new vertex remains a simplex. The empty face is allowed in the link, so
the singleton `{v}` in the star is represented. -/
def memoryRipsVertexLink {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) : Set (Finset V) :=
  {τ | τ ⊆ vertices ∧
    (∀ x ∈ τ, ∀ y ∈ τ, dist (encode x) (encode y) ≤ (scale : ℝ)) ∧
    (∀ x ∈ τ, dist (encode v) (encode x) ≤ (scale : ℝ))}

/-- The nonempty faces of the fresh-vertex link form a Mathlib
pre-abstract simplicial complex. `memoryRipsVertexLink` retains the empty
face for the standard link equation; this object uses Mathlib's convention
that complex carriers contain only nonempty faces. -/
def memoryRipsVertexLinkComplex {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) : PreAbstractSimplicialComplex V where
  faces := {τ | τ.Nonempty ∧ τ ∈ memoryRipsVertexLink vertices encode scale v}
  isRelLowerSet_faces := by
    intro τ hτ
    rcases hτ with ⟨hne, hlink⟩
    refine ⟨hne, ?_⟩
    intro σ hστ hσ
    refine ⟨hσ, ?_⟩
    rcases hlink with ⟨hsub, hdiam, hnear⟩
    refine ⟨Finset.Subset.trans hστ hsub, ?_, ?_⟩
    · intro x hx y hy
      exact hdiam x (hστ hx) y (hστ hy)
    · intro x hx
      exact hnear x (hστ hx)

/-- Forgetting the empty face identifies the Rips link complex with the
nonempty part of the full link face set. -/
theorem memoryRipsVertexLinkComplex_faces {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) :
    (memoryRipsVertexLinkComplex vertices encode scale v).faces =
      {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧ τ.Nonempty} := by
  ext τ
  simp [memoryRipsVertexLinkComplex, and_comm]

/-- Enlarging the metric scale only adds faces to a fixed fresh-vertex link.
Both the old-cloud diameter condition and the new-vertex adjacency condition
are preserved by the same cutoff inequality. -/
theorem memoryRipsVertexLink_mono {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {r s : ℝ≥0} (hrs : r ≤ s) (v : V) :
    memoryRipsVertexLink vertices encode r v ⊆
      memoryRipsVertexLink vertices encode s v := by
  intro τ hτ
  rcases hτ with ⟨hsub, hdiam, hnear⟩
  refine ⟨hsub, ?_, ?_⟩
  · intro x hx y hy
    exact (hdiam x hx y hy).trans (NNReal.coe_le_coe.mpr hrs)
  · intro x hx
    exact (hnear x hx).trans (NNReal.coe_le_coe.mpr hrs)

/-- The nonempty simplicial link complexes form an inclusion filtration as
the Rips scale increases. -/
theorem memoryRipsVertexLinkComplex_mono {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {r s : ℝ≥0} (hrs : r ≤ s) (v : V) :
    memoryRipsVertexLinkComplex vertices encode r v ≤
      memoryRipsVertexLinkComplex vertices encode s v := by
  intro τ hτ
  rcases hτ with ⟨hne, hlink⟩
  exact ⟨hne, memoryRipsVertexLink_mono vertices encode hrs v hlink⟩

/-- Enlarging the old point cloud only adds faces to the link of a fixed
vertex. The metric and adjacency tests are unchanged; only the ambient vertex
subset is transported. -/
theorem memoryRipsVertexLink_mono_vertices {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (hvertices : vertices ⊆ largerVertices)
    (scale : ℝ≥0) (v : V) :
    memoryRipsVertexLink vertices encode scale v ⊆
      memoryRipsVertexLink largerVertices encode scale v := by
  intro τ hτ
  rcases hτ with ⟨hsub, hdiam, hnear⟩
  exact ⟨Finset.Subset.trans hsub hvertices, hdiam, hnear⟩

/-- Vertex inclusion induces a simplicial inclusion of links at fixed scale. -/
theorem memoryRipsVertexLinkComplex_mono_vertices {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    {vertices largerVertices : Finset V} (encode : V → X)
    (hvertices : vertices ⊆ largerVertices) (scale : ℝ≥0) (v : V) :
    memoryRipsVertexLinkComplex vertices encode scale v ≤
      memoryRipsVertexLinkComplex largerVertices encode scale v := by
  intro τ hτ
  rcases hτ with ⟨hne, hlink⟩
  exact ⟨hne,
    memoryRipsVertexLink_mono_vertices encode hvertices scale v hlink⟩

/-- The link inclusion is monotone jointly in both inputs: adding old
vertices and increasing the Rips radius commute at the level of faces. -/
theorem memoryRipsVertexLinkComplex_mono_vertices_scale {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    {vertices largerVertices : Finset V} (encode : V → X)
    (hvertices : vertices ⊆ largerVertices) {r s : ℝ≥0} (hrs : r ≤ s)
    (v : V) :
    memoryRipsVertexLinkComplex vertices encode r v ≤
      memoryRipsVertexLinkComplex largerVertices encode s v := by
  exact (memoryRipsVertexLinkComplex_mono_vertices encode hvertices r v).trans
    (memoryRipsVertexLinkComplex_mono largerVertices encode hrs v)

/-- The closed star of a vertex in the enlarged Rips complex. Its faces are
precisely the nonempty Rips faces that can be joined to `v`; unlike the
coface-only update set, this carrier is downward closed. -/
def memoryRipsVertexStar {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) : PreAbstractSimplicialComplex V where
  faces := {σ | σ ∈ memoryRipsFaces (insert v vertices) encode scale ∧
    ∀ x ∈ σ, dist (encode v) (encode x) ≤ (scale : ℝ)}
  isRelLowerSet_faces := by
    intro σ hσ
    rcases hσ with ⟨hface, hnear⟩
    rcases hface with ⟨hne, hsub, hdiam⟩
    refine ⟨hne, ?_⟩
    intro τ hτσ hτ
    refine ⟨⟨hτ, Finset.Subset.trans hτσ hsub, ?_⟩, ?_⟩
    · intro x hx y hy
      exact hdiam x (hτσ hx) y (hτσ hy)
    · intro x hx
      exact hnear x (hτσ hx)

/-- The closed stars of a fixed inserted vertex also increase with the
Rips scale, as actual simplicial subcomplexes. -/
theorem memoryRipsVertexStar_mono {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {r s : ℝ≥0} (hrs : r ≤ s) (v : V) :
    memoryRipsVertexStar vertices encode r v ≤
      memoryRipsVertexStar vertices encode s v := by
  intro σ hσ
  rcases hσ with ⟨hface, hnear⟩
  refine ⟨?_, ?_⟩
  · exact memoryRipsComplex_mono (insert v vertices) encode hrs hface
  · intro x hx
    exact (hnear x hx).trans (NNReal.coe_le_coe.mpr hrs)

/-- Enlarging the old point cloud transports the closed star of the same
inserted vertex into the enlarged closed star at a fixed Rips scale. -/
theorem memoryRipsVertexStar_mono_vertices {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (hvertices : vertices ⊆ largerVertices)
    (scale : ℝ≥0) (v : V) :
    memoryRipsVertexStar vertices encode scale v ≤
      memoryRipsVertexStar largerVertices encode scale v := by
  intro σ hσ
  rcases hσ with ⟨hface, hnear⟩
  exact ⟨memoryRipsComplex_mono_vertices encode scale
      (Finset.insert_subset_insert (a := v) hvertices) hface, hnear⟩

/-- The closed-star inclusion is monotone jointly in the Rips cutoff and in
the old point cloud, so the two update directions compose as subcomplex
inclusions. -/
theorem memoryRipsVertexStar_mono_vertices_scale {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    {vertices largerVertices : Finset V} (encode : V → X)
    (hvertices : vertices ⊆ largerVertices) {r s : ℝ≥0} (hrs : r ≤ s)
    (v : V) :
    memoryRipsVertexStar vertices encode r v ≤
      memoryRipsVertexStar largerVertices encode s v := by
  exact (memoryRipsVertexStar_mono_vertices encode hvertices r v).trans
    (memoryRipsVertexStar_mono largerVertices encode hrs v)

/-- Every coface containing the inserted vertex lies in the closed star. -/
theorem memoryRipsVertexCofaces_subset_closedStar {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) (v : V) :
    memoryRipsVertexCofaces vertices encode scale v ⊆
      (memoryRipsVertexStar vertices encode scale v).faces := by
  intro σ hσ
  change σ.Nonempty ∧ σ ⊆ insert v vertices ∧
    (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)) ∧ v ∈ σ at hσ
  rcases hσ with ⟨hne, hsub, hdiam, hvin⟩
  refine ⟨⟨hne, hsub, hdiam⟩, ?_⟩
  intro x hx
  exact hdiam v hvin x hx

/-- The closed star is the union of the cofaces containing the vertex and the
nonempty faces of its old-cloud link.
The empty link face is omitted because Mathlib's `PreAbstractSimplicialComplex`
stores only nonempty faces. -/
theorem memoryRipsVertexStar_faces_eq_cofaces_union_link {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) (v : V) :
    (memoryRipsVertexStar vertices encode scale v).faces =
      memoryRipsVertexCofaces vertices encode scale v ∪
        {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧ τ.Nonempty} := by
  ext σ
  constructor
  · rintro ⟨hface, hnear⟩
    rcases hface with ⟨hne, hsub, hdiam⟩
    by_cases hvin : v ∈ σ
    · exact Or.inl ⟨hne, hsub, hdiam, hvin⟩
    · right
      refine ⟨?_, hne⟩
      refine ⟨?_, hdiam, hnear⟩
      intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxOld
      · exact False.elim (hvin hx)
      · exact hxOld
  · rintro (hcoface | ⟨hlink, hne⟩)
    · exact memoryRipsVertexCofaces_subset_closedStar vertices encode scale v hcoface
    · rcases hlink with ⟨hsub, hdiam, hnear⟩
      exact ⟨⟨hne, Finset.Subset.trans hsub (Finset.subset_insert v vertices), hdiam⟩,
        hnear⟩

/-- The same insertion decomposition phrased entirely with Mathlib
simplicial-complex carriers. -/
theorem memoryRipsVertexStar_faces_eq_cofaces_union_linkComplex
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) :
    (memoryRipsVertexStar vertices encode scale v).faces =
      memoryRipsVertexCofaces vertices encode scale v ∪
        (memoryRipsVertexLinkComplex vertices encode scale v).faces := by
  calc
    (memoryRipsVertexStar vertices encode scale v).faces =
        memoryRipsVertexCofaces vertices encode scale v ∪
          {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧ τ.Nonempty} :=
      memoryRipsVertexStar_faces_eq_cofaces_union_link
        vertices encode scale v
    _ = memoryRipsVertexCofaces vertices encode scale v ∪
          (memoryRipsVertexLinkComplex vertices encode scale v).faces := by
      rw [memoryRipsVertexLinkComplex_faces]

/-- For a fresh inserted vertex, the new cofaces and the nonempty link faces
are disjoint: every coface contains `v`, while every link face is contained
in the old vertex set. -/
theorem memoryRipsVertexCofaces_disjoint_linkComplex
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    Disjoint (memoryRipsVertexCofaces vertices encode scale v)
      (memoryRipsVertexLinkComplex vertices encode scale v).faces := by
  rw [Set.disjoint_left]
  intro σ hcoface hlink
  change σ.Nonempty ∧ σ ⊆ insert v vertices ∧
    (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)) ∧ v ∈ σ
    at hcoface
  rw [memoryRipsVertexLinkComplex_faces] at hlink
  simp only [Set.mem_ofPred_eq] at hlink
  rcases hcoface with ⟨_, _, _, hvin⟩
  rcases hlink with ⟨⟨hsub, _, _⟩, _⟩
  exact hv (hsub hvin)

/-- Exact face-count update for the closed star under insertion of a fresh
vertex. This is the cardinal consequence of the disjoint coface/link
decomposition, not a homology or barcode update theorem. -/
theorem memoryRipsVertexStar_ncard_eq_cofaces_add_linkComplex
    {V X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsVertexStar vertices encode scale v).faces =
      Set.ncard (memoryRipsVertexCofaces vertices encode scale v) +
        Set.ncard (memoryRipsVertexLinkComplex vertices encode scale v).faces := by
  rw [memoryRipsVertexStar_faces_eq_cofaces_union_linkComplex
    vertices encode scale v,
    Set.ncard_union_eq
      (memoryRipsVertexCofaces_disjoint_linkComplex
        vertices encode scale v hv)]

/-- The nonempty link complex has one fewer face than the full link face set,
because the latter includes the empty face. -/
theorem memoryRipsVertexLinkComplex_ncard_eq_link_sub_one
    {V X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) (v : V) :
    Set.ncard (memoryRipsVertexLinkComplex vertices encode scale v).faces =
      Set.ncard (memoryRipsVertexLink vertices encode scale v) - 1 := by
  have hempty : (∅ : Finset V) ∈ memoryRipsVertexLink vertices encode scale v := by
    simp [memoryRipsVertexLink]
  have hfaces : (memoryRipsVertexLinkComplex vertices encode scale v).faces =
      memoryRipsVertexLink vertices encode scale v \ {(∅ : Finset V)} := by
    ext τ
    simp [memoryRipsVertexLinkComplex_faces, Finset.nonempty_iff_ne_empty]
  rw [hfaces, Set.ncard_sdiff_singleton_of_mem hempty]

/-- For a vertex absent from the old cloud, adjoining it identifies link
faces bijectively with new cofaces containing `v`. This is the exact
combinatorial update shape: the new simplices containing `v` are precisely
`v` joined to a face of its old-vertex link. -/
def memoryRipsVertexCofacesEquivLink {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) (hv : v ∉ vertices) :
    {σ : Finset V // σ ∈ memoryRipsVertexCofaces vertices encode scale v} ≃
      {τ : Finset V // τ ∈ memoryRipsVertexLink vertices encode scale v} where
  toFun σ := ⟨σ.1.erase v, by
    change σ.1.erase v ⊆ vertices ∧
      (∀ x ∈ σ.1.erase v, ∀ y ∈ σ.1.erase v,
        dist (encode x) (encode y) ≤ (scale : ℝ)) ∧
      (∀ x ∈ σ.1.erase v,
        dist (encode v) (encode x) ≤ (scale : ℝ))
    have hstar := σ.2
    change σ.1.Nonempty ∧ σ.1 ⊆ insert v vertices ∧
      (∀ x ∈ σ.1, ∀ y ∈ σ.1,
        dist (encode x) (encode y) ≤ (scale : ℝ)) ∧ v ∈ σ.1 at hstar
    rcases hstar with ⟨hne, hsub, hdiam, hvin⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      have hx' := (Finset.mem_erase.mp hx).2
      rcases Finset.mem_insert.mp (hsub hx') with hEq | hxOld
      · exact False.elim ((Finset.mem_erase.mp hx).1 hEq)
      · exact hxOld
    · intro x hx y hy
      exact hdiam x (Finset.mem_of_mem_erase hx)
        y (Finset.mem_of_mem_erase hy)
    · intro x hx
      exact hdiam v hvin x (Finset.mem_of_mem_erase hx)⟩
  invFun τ := ⟨insert v τ.1, by
    change (insert v τ.1).Nonempty ∧
      insert v τ.1 ⊆ insert v vertices ∧
      (∀ x ∈ insert v τ.1, ∀ y ∈ insert v τ.1,
        dist (encode x) (encode y) ≤ (scale : ℝ)) ∧
      v ∈ insert v τ.1
    rcases τ.2 with ⟨hsub, hdiam, hvdist⟩
    refine ⟨by simp, Finset.insert_subset (Finset.mem_insert_self v vertices)
      (Finset.Subset.trans hsub (Finset.subset_insert v vertices)), ?_,
      Finset.mem_insert_self v τ.1⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxOld
    · rcases Finset.mem_insert.mp hy with rfl | hyOld
      · simp only [dist_self]
        exact NNReal.coe_nonneg scale
      · exact hvdist y hyOld
    · rcases Finset.mem_insert.mp hy with rfl | hyOld
      · simpa [dist_comm] using hvdist x hxOld
      · exact hdiam x hxOld y hyOld⟩
  left_inv σ := by
    apply Subtype.ext
    change insert v (σ.1.erase v) = σ.1
    have hstar := σ.2
    change σ.1.Nonempty ∧ σ.1 ⊆ insert v vertices ∧
      (∀ x ∈ σ.1, ∀ y ∈ σ.1,
        dist (encode x) (encode y) ≤ (scale : ℝ)) ∧ v ∈ σ.1 at hstar
    rw [Finset.insert_erase hstar.2.2.2]
  right_inv τ := by
    apply Subtype.ext
    change (insert v τ.1).erase v = τ.1
    have hvτ : v ∉ τ.1 := fun hmem => hv (τ.2.1 hmem)
    rw [Finset.erase_insert hvτ]

/-- A fresh vertex's new cofaces are counted by the faces of its old-cloud
link. This is a finite-set cardinality consequence of the coface--link
equivalence, with no homology or persistence claim. -/
theorem memoryRipsVertexCofaces_ncard_eq_link {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsVertexCofaces vertices encode scale v) =
      Set.ncard (memoryRipsVertexLink vertices encode scale v) := by
  exact Set.ncard_congr'
    (memoryRipsVertexCofacesEquivLink vertices encode scale v hv)

/-- Exact closed-star face count in terms of the full link, whose cardinality
includes the empty face: `|star(v)| = 2 |link(v)| - 1`. -/
theorem memoryRipsVertexStar_ncard_eq_two_mul_link_sub_one
    {V X : Type*} [DecidableEq V] [Fintype V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsVertexStar vertices encode scale v).faces =
      2 * Set.ncard (memoryRipsVertexLink vertices encode scale v) - 1 := by
  rw [memoryRipsVertexStar_ncard_eq_cofaces_add_linkComplex
    vertices encode scale v hv,
    memoryRipsVertexCofaces_ncard_eq_link vertices encode scale v hv,
    memoryRipsVertexLinkComplex_ncard_eq_link_sub_one]
  omega

/-- Cofaces having one more vertex than a link face are exactly its
cardinality-graded link faces. -/
def memoryRipsVertexCofaces_succCardinalityEquivLink {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) (n : ℕ) :
    {σ : Finset V // σ ∈ memoryRipsVertexCofaces vertices encode scale v ∧
      σ.card = n + 1} ≃
    {τ : Finset V // τ ∈ memoryRipsVertexLink vertices encode scale v ∧
      τ.card = n} := by
  let e := memoryRipsVertexCofacesEquivLink vertices encode scale v hv
  let eCard :
      {σ : {σ : Finset V // σ ∈ memoryRipsVertexCofaces vertices encode scale v} //
        σ.1.card = n + 1} ≃
      {τ : {τ : Finset V // τ ∈ memoryRipsVertexLink vertices encode scale v} //
        τ.1.card = n} :=
    e.subtypeEquiv
      (p := fun σ => σ.1.card = n + 1)
      (q := fun τ => τ.1.card = n) (fun σ => by
    change σ.1.card = n + 1 ↔ (σ.1.erase v).card = n
    have hvσ : v ∈ σ.1 := σ.2.2.2.2
    have hcard := Finset.card_erase_add_one hvσ
    omega)
  exact (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun σ : Finset V => σ ∈ memoryRipsVertexCofaces vertices encode scale v)
      (fun σ => σ.card = n + 1)).symm.trans <|
    eCard.trans (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun τ : Finset V => τ ∈ memoryRipsVertexLink vertices encode scale v)
      (fun τ => τ.card = n))

/-- Cofaces of size `n + 1` and link faces of size `n` have equal finite
cardinality, by the explicit erase/adjoin equivalence. -/
theorem memoryRipsVertexCofaces_succCardinality_ncard_eq_link {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) (n : ℕ) :
    Set.ncard {σ | σ ∈ memoryRipsVertexCofaces vertices encode scale v ∧
        σ.card = n + 1} =
      Set.ncard {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧
        τ.card = n} := by
  exact Set.ncard_congr'
    (memoryRipsVertexCofaces_succCardinalityEquivLink
      vertices encode scale v hv n)

/-- Inserting a vertex updates the Rips face set by retaining all old
faces and adjoining exactly the new cofaces that contain the vertex. This is a
face-level incremental update identity; it makes no claim about barcode
decomposition or the cost of computing persistence. -/
theorem memoryRipsFaces_insert_vertex {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) (v : V) :
    memoryRipsFaces (insert v vertices) encode scale =
      memoryRipsFaces vertices encode scale ∪
        memoryRipsVertexCofaces vertices encode scale v := by
  ext σ
  constructor
  · intro hσ
    change σ.Nonempty ∧ σ ⊆ insert v vertices ∧
      (∀ x ∈ σ, ∀ y ∈ σ, dist (encode x) (encode y) ≤ (scale : ℝ)) at hσ
    rcases hσ with ⟨hne, hsub, hdiam⟩
    by_cases hvin : v ∈ σ
    · exact Or.inr ⟨hne, hsub, hdiam, hvin⟩
    · left
      refine ⟨hne, ?_, hdiam⟩
      intro x hx
      have hx' : x = v ∨ x ∈ vertices := Finset.mem_insert.mp (hsub hx)
      rcases hx' with rfl | hxold
      · exact False.elim (hvin hx)
      · exact hxold
  · intro hσ
    rcases hσ with hσ | hσ
    · exact ⟨hσ.1,
        Finset.Subset.trans hσ.2.1 (Finset.subset_insert v vertices),
        hσ.2.2⟩
    · exact ⟨hσ.1, hσ.2.1, hσ.2.2.1⟩

/-- When the inserted vertex was not already present, the old faces and the
new faces containing it are disjoint. This turns the insertion identity into
a disjoint decomposition at the face-set level. -/
theorem memoryRipsFaces_old_disjoint_vertexCofaces {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    memoryRipsFaces vertices encode scale ∩
      memoryRipsVertexCofaces vertices encode scale v = ∅ := by
  ext σ
  constructor
  · rintro ⟨hOld, hStar⟩
    change σ.Nonempty ∧ σ ⊆ vertices ∧
      (∀ x ∈ σ, ∀ y ∈ σ,
        dist (encode x) (encode y) ≤ (scale : ℝ)) at hOld
    change σ.Nonempty ∧ σ ⊆ insert v vertices ∧
      (∀ x ∈ σ, ∀ y ∈ σ,
        dist (encode x) (encode y) ≤ (scale : ℝ)) ∧ v ∈ σ at hStar
    exact False.elim (hv (hOld.2.1 hStar.2.2.2))
  · intro hEmpty
    simp at hEmpty

/-- Inserting a fresh point decomposes each cardinality layer into old faces
of that cardinality and new cofaces of the same cardinality. -/
theorem memoryRipsFacesOfCardinality_insert_vertex {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (n : ℕ) :
    memoryRipsFacesOfCardinality (insert v vertices) encode scale n =
      memoryRipsFacesOfCardinality vertices encode scale n ∪
        {σ | σ ∈ memoryRipsVertexCofaces vertices encode scale v ∧ σ.card = n} := by
  ext σ
  change (σ ∈ memoryRipsFaces (insert v vertices) encode scale ∧ σ.card = n) ↔
    (σ ∈ memoryRipsFaces vertices encode scale ∧ σ.card = n) ∨
      (σ ∈ memoryRipsVertexCofaces vertices encode scale v ∧ σ.card = n)
  rw [memoryRipsFaces_insert_vertex]
  simp only [Set.mem_union]
  constructor
  · rintro ⟨h | h, hn⟩
    · exact Or.inl ⟨h, hn⟩
    · exact Or.inr ⟨h, hn⟩
  · rintro (⟨h, hn⟩ | ⟨h, hn⟩)
    · exact ⟨Or.inl h, hn⟩
    · exact ⟨Or.inr h, hn⟩

/-- The cardinality-layer decomposition is disjoint for a fresh vertex. -/
theorem memoryRipsFacesOfCardinality_insert_vertex_disjoint {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (n : ℕ) (hv : v ∉ vertices) :
    Disjoint (memoryRipsFacesOfCardinality vertices encode scale n)
      {σ | σ ∈ memoryRipsVertexCofaces vertices encode scale v ∧ σ.card = n} := by
  apply Disjoint.mono (by intro σ h; exact h.1) (by intro σ h; exact h.1)
  exact Set.disjoint_iff_inter_eq_empty.mpr
    (memoryRipsFaces_old_disjoint_vertexCofaces vertices encode scale v hv)

/-- The f-vector entry for each fixed face cardinality updates additively when
a fresh vertex is inserted. -/
theorem memoryRipsFacesOfCardinality_ncard_insert_vertex {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (n : ℕ) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsFacesOfCardinality (insert v vertices) encode scale n) =
      Set.ncard (memoryRipsFacesOfCardinality vertices encode scale n) +
        Set.ncard {σ | σ ∈ memoryRipsVertexCofaces vertices encode scale v ∧ σ.card = n} := by
  rw [memoryRipsFacesOfCardinality_insert_vertex]
  exact Set.ncard_union_eq
    (memoryRipsFacesOfCardinality_insert_vertex_disjoint
      vertices encode scale v n hv)
    (Set.toFinite _) (Set.toFinite _)

/-- In the f-vector, the insertion increment at size `n + 1` is the number of
size-`n` faces in the old-cloud link. This is a face-count identity, not a
homology or barcode update formula. -/
theorem memoryRipsFacesOfCardinality_ncard_insert_vertex_eq_link {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (n : ℕ) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsFacesOfCardinality (insert v vertices) encode scale
        (n + 1)) =
      Set.ncard (memoryRipsFacesOfCardinality vertices encode scale (n + 1)) +
        Set.ncard {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧
          τ.card = n} := by
  rw [memoryRipsFacesOfCardinality_ncard_insert_vertex
      vertices encode scale v (n + 1) hv,
    memoryRipsVertexCofaces_succCardinality_ncard_eq_link
      vertices encode scale v hv n]

/-- For a finite point cloud and a fresh vertex, the number of Rips faces after
insertion is the sum of the old face count and the new-coface count. This
is an exact face-count update, not a homology or barcode update formula. -/
theorem memoryRipsFaces_ncard_insert_vertex {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsFaces (insert v vertices) encode scale) =
      Set.ncard (memoryRipsFaces vertices encode scale) +
        Set.ncard (memoryRipsVertexCofaces vertices encode scale v) := by
  have hdisj : Disjoint (memoryRipsFaces vertices encode scale)
      (memoryRipsVertexCofaces vertices encode scale v) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact memoryRipsFaces_old_disjoint_vertexCofaces vertices encode scale v hv
  rw [memoryRipsFaces_insert_vertex]
  exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)

/-- The face-count increment for a fresh point is exactly its link count.
The theorem is the face-level cardinality form of the coface--link
correspondence, and says nothing by itself about homology or barcodes. -/
theorem memoryRipsFaces_ncard_insert_vertex_eq_link {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (v : V) (hv : v ∉ vertices) :
    Set.ncard (memoryRipsFaces (insert v vertices) encode scale) =
      Set.ncard (memoryRipsFaces vertices encode scale) +
        Set.ncard (memoryRipsVertexLink vertices encode scale v) := by
  rw [memoryRipsFaces_ncard_insert_vertex vertices encode scale v hv,
    memoryRipsVertexCofaces_ncard_eq_link vertices encode scale v hv]

/-- The diameter bound of a finite memory point cloud, computed as the
iterated finite supremum of pairwise distances. The empty cloud has bound zero. -/
def memoryRipsDiameter {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X) : ℝ≥0 :=
  vertices.sup (fun x => vertices.sup (fun y =>
    (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0)))

/-- Enlarging the vertex set cannot decrease the finite point-cloud
diameter. -/
theorem memoryRipsDiameter_mono_vertices {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (hvertices : vertices ⊆ largerVertices) :
    memoryRipsDiameter vertices encode ≤ memoryRipsDiameter largerVertices encode := by
  unfold memoryRipsDiameter
  apply Finset.sup_le
  intro x hx
  apply Finset.sup_le
  intro y hy
  exact (Finset.le_sup (f := fun y =>
      (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0)) (hvertices hy)).trans
    (Finset.le_sup (f := fun x => largerVertices.sup (fun y =>
      (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0))) (hvertices hx))

/-- Every pair of vertices lies below the finite point-cloud diameter. -/
theorem memoryRips_dist_le_diameter {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {x y : V} (hx : x ∈ vertices) (hy : y ∈ vertices) :
    dist (encode x) (encode y) ≤ (memoryRipsDiameter vertices encode : ℝ) := by
  have hinner :
      (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0) ≤
        vertices.sup (fun y =>
          (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0)) :=
    Finset.le_sup (f := fun y =>
      (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0)) hy
  have houter :
      vertices.sup (fun y =>
        (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0)) ≤
          memoryRipsDiameter vertices encode :=
    Finset.le_sup (f := fun x => vertices.sup (fun y =>
      (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0))) hx
  have hbound :
      (⟨dist (encode x) (encode y), dist_nonneg⟩ : ℝ≥0) ≤
        memoryRipsDiameter vertices encode := hinner.trans houter
  exact NNReal.coe_le_coe.mpr hbound

/-- At any scale at least the point-cloud diameter, the Rips complex has
exactly the nonempty subsets of its vertex set as faces. -/
theorem memoryRipsComplex_faces_of_diameter_le {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {scale : ℝ≥0}
    (hscale : memoryRipsDiameter vertices encode ≤ scale)
    (σ : Finset V) :
    σ ∈ memoryRipsComplex vertices encode scale ↔
      σ.Nonempty ∧ σ ⊆ vertices := by
  constructor
  · intro hσ
    exact ⟨hσ.1, hσ.2.1⟩
  · rintro ⟨hne, hvertices⟩
    refine ⟨hne, hvertices, ?_⟩
    intro x hx y hy
    have hdist := memoryRips_dist_le_diameter vertices encode
      (hvertices hx) (hvertices hy)
    have hcut : (memoryRipsDiameter vertices encode : ℝ) ≤ (scale : ℝ) :=
      NNReal.coe_le_coe.mpr hscale
    exact hdist.trans hcut

/-- At or above the diameter, every positive-cardinality layer of the Rips
complex has the binomial face count: its `n + 1` vertex faces are exactly the
`(n + 1)`-element subsets of the point cloud. -/
theorem memoryRipsFacesOfCardinality_ncard_of_diameter_le {V X : Type*}
    [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hscale : memoryRipsDiameter vertices encode ≤ scale) (n : ℕ) :
    Set.ncard (memoryRipsFacesOfCardinality vertices encode scale (n + 1)) =
      Nat.choose vertices.card (n + 1) := by
  have hfaces : memoryRipsFacesOfCardinality vertices encode scale (n + 1) =
      (vertices.powersetCard (n + 1) : Set (Finset V)) := by
    ext σ
    simp only [memoryRipsFacesOfCardinality, memoryRipsFaces,
      Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hface, hcard⟩
      change σ.Nonempty ∧ σ ⊆ vertices ∧ _ at hface
      exact ⟨hface.2.1, hcard⟩
    · rintro ⟨hsub, hcard⟩
      have hcardpos : 0 < σ.card := by rw [hcard]; omega
      have hne : σ.Nonempty := Finset.card_pos.mp hcardpos
      have hmem : σ ∈ memoryRipsComplex vertices encode scale :=
        (memoryRipsComplex_faces_of_diameter_le vertices encode hscale σ).2
          ⟨hne, hsub⟩
      change σ ∈ memoryRipsFaces vertices encode scale at hmem
      exact ⟨hmem, hcard⟩
  rw [hfaces, Set.ncard_coe_finset, Finset.card_powersetCard]

/-- Above the diameter of the enlarged cloud, the cardinality-`n` part of a
fresh vertex's link is exactly the `n`-element subsets of the old cloud. -/
theorem memoryRipsVertexLink_cardinality_ncard_of_insert_diameter_le
    {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (v : V) {scale : ℝ≥0}
    (hscale : memoryRipsDiameter (insert v vertices) encode ≤ scale) (n : ℕ) :
    Set.ncard {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧ τ.card = n} =
      Nat.choose vertices.card n := by
  have hfaces : {τ | τ ∈ memoryRipsVertexLink vertices encode scale v ∧ τ.card = n} =
      (vertices.powersetCard n : Set (Finset V)) := by
    ext τ
    simp only [memoryRipsVertexLink, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hlink, hcard⟩
      exact ⟨hlink.1, hcard⟩
    · rintro ⟨hsub, hcard⟩
      refine ⟨?_, hcard⟩
      refine ⟨hsub, ?_, ?_⟩
      · intro x hx y hy
        have hx' : x ∈ insert v vertices := Finset.mem_insert_of_mem (hsub hx)
        have hy' : y ∈ insert v vertices := Finset.mem_insert_of_mem (hsub hy)
        have hdist := memoryRips_dist_le_diameter (insert v vertices) encode hx' hy'
        exact hdist.trans (NNReal.coe_le_coe.mpr hscale)
      · intro x hx
        have hx' : x ∈ insert v vertices := Finset.mem_insert_of_mem (hsub hx)
        have hdist := memoryRips_dist_le_diameter (insert v vertices) encode
          (Finset.mem_insert_self v vertices) hx'
        exact hdist.trans (NNReal.coe_le_coe.mpr hscale)
  rw [hfaces, Set.ncard_coe_finset, Finset.card_powersetCard]

/-- At a scale covering the enlarged point cloud, adding one fresh vertex
updates the Rips `n`-simplex count by Pascal's binomial recurrence. -/
theorem memoryRipsFacesOfCardinality_ncard_insert_vertex_of_diameter_le
    {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (v : V) (hv : v ∉ vertices)
    {scale : ℝ≥0}
    (hscale : memoryRipsDiameter (insert v vertices) encode ≤ scale) (n : ℕ) :
    Set.ncard (memoryRipsFacesOfCardinality (insert v vertices) encode scale (n + 1)) =
      Nat.choose (insert v vertices).card (n + 1) := by
  have hscaleOld : memoryRipsDiameter vertices encode ≤ scale :=
    (memoryRipsDiameter_mono_vertices encode (Finset.subset_insert v vertices)).trans hscale
  rw [memoryRipsFacesOfCardinality_ncard_insert_vertex_eq_link
      vertices encode scale v n hv,
    memoryRipsFacesOfCardinality_ncard_of_diameter_le
      vertices encode hscaleOld n,
    memoryRipsVertexLink_cardinality_ncard_of_insert_diameter_le
      vertices encode v hscale n,
    Finset.card_insert_of_notMem hv,
    Nat.choose_succ_succ']
  exact Nat.add_comm _ _

/-- At a scale covering the enlarged cloud, the number of new `n`-simplex
faces contributed by a fresh vertex is exactly the binomial count of its
`(n - 1)`-simplex link, expressed as `choose |vertices| n`. -/
theorem memoryRipsFacesOfCardinality_ncard_insert_vertex_update_of_diameter_le
    {V X : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (v : V) (hv : v ∉ vertices)
    {scale : ℝ≥0}
    (hscale : memoryRipsDiameter (insert v vertices) encode ≤ scale) (n : ℕ) :
    Set.ncard (memoryRipsFacesOfCardinality (insert v vertices) encode scale (n + 1)) =
      Set.ncard (memoryRipsFacesOfCardinality vertices encode scale (n + 1)) +
        Nat.choose vertices.card n := by
  have hscaleOld : memoryRipsDiameter vertices encode ≤ scale :=
    (memoryRipsDiameter_mono_vertices encode (Finset.subset_insert v vertices)).trans hscale
  rw [memoryRipsFacesOfCardinality_ncard_insert_vertex_eq_link
      vertices encode scale v n hv,
    memoryRipsFacesOfCardinality_ncard_of_diameter_le
      vertices encode hscaleOld n,
    memoryRipsVertexLink_cardinality_ncard_of_insert_diameter_le
      vertices encode v hscale n]

/-- Above the point-cloud diameter, changing the scale does not change the
face poset up to the identity on underlying vertex subsets. -/
def memoryRipsFacePosetEquiv_of_diameter_le {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {r s : ℝ≥0}
    (hr : memoryRipsDiameter vertices encode ≤ r)
    (hs : memoryRipsDiameter vertices encode ≤ s) :
    {σ : Finset V // σ ∈ memoryRipsComplex vertices encode r} ≃
      {σ : Finset V // σ ∈ memoryRipsComplex vertices encode s} where
  toFun σ := ⟨σ.1,
    (memoryRipsComplex_faces_of_diameter_le vertices encode hs σ.1).2
      ((memoryRipsComplex_faces_of_diameter_le vertices encode hr σ.1).1 σ.2)⟩
  invFun σ := ⟨σ.1,
    (memoryRipsComplex_faces_of_diameter_le vertices encode hr σ.1).2
      ((memoryRipsComplex_faces_of_diameter_le vertices encode hs σ.1).1 σ.2)⟩
  left_inv σ := by
    apply Subtype.ext
    rfl
  right_inv σ := by
    apply Subtype.ext
    rfl

/-- The Rips face-poset inclusion between two scales beyond the diameter is
an order isomorphism. Thus the tail of the face-poset filtration is constant
up to order isomorphism. -/
def memoryRipsFacePosetOrderIso_of_diameter_le {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {r s : ℝ≥0}
    (hr : memoryRipsDiameter vertices encode ≤ r)
    (hs : memoryRipsDiameter vertices encode ≤ s) :
    {σ : Finset V // σ ∈ memoryRipsComplex vertices encode r} ≃o
      {σ : Finset V // σ ∈ memoryRipsComplex vertices encode s} where
  toEquiv := memoryRipsFacePosetEquiv_of_diameter_le
    vertices encode hr hs
  map_rel_iff' := by
    intro a b
    rfl

/-- The Vietoris–Rips complexes form a functorial filtration over the ordered
set of nonnegative scales. Its arrows are inclusions induced by monotonicity. -/
def memoryRipsFiltration {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) :
    ℝ≥0 ⥤ PreAbstractSimplicialComplex V where
  obj scale := memoryRipsComplex vertices encode scale
  map f := homOfLE (memoryRipsComplex_mono vertices encode (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Translation of the Rips scale parameter by `2ε`, the scale shift associated
with an `ε`-uniform perturbation of a point-cloud encoding. -/
def memoryRipsScaleShift (ε : ℝ≥0) : ℝ≥0 ⥤ ℝ≥0 where
  obj r := r + 2 * ε
  map f := homOfLE (add_le_add_left (leOfHom f) (2 * ε))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A uniform perturbation gives a natural map of Rips filtrations after the
`2ε` scale shift. Naturality expresses that changing scale commutes with the
inclusion induced by the perturbation. -/
def memoryRipsFiltration_perturbation
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    memoryRipsFiltration vertices encode ⟶
      memoryRipsScaleShift ε ⋙ memoryRipsFiltration vertices other :=
  { app := fun r => homOfLE (memoryRipsComplex_mono_encode_perturbation
      (r := r) (ε := ε) vertices encode other hclose)
    naturality := by
      intro r s f
      exact Subsingleton.elim _ _ }

/-- The two perturbation inclusions compose to the ordinary scale inclusion.
Thus the `2ε` maps in opposite directions satisfy the round-trip law at the
combined `4ε` shift, at each scale. -/
theorem memoryRipsComplex_perturbation_roundTrip
    {V X : Type*} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (r ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    homOfLE (memoryRipsComplex_mono_encode_perturbation
        (r := r) (ε := ε)
        vertices encode other hclose) ≫
      homOfLE (memoryRipsComplex_mono_encode_perturbation
        (r := r + 2 * ε) (ε := ε)
        vertices other encode
        (fun x hx => by simpa [dist_comm] using hclose x hx)) =
    homOfLE (memoryRipsComplex_mono vertices encode
      (show r ≤ (r + 2 * ε) + 2 * ε from by
        exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
          (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)))) := by
  exact Subsingleton.elim _ _

/-- A vertex-set inclusion induces a natural transformation between the
corresponding scale-indexed Rips-complex filtrations. Naturality expresses
that adding vertices and increasing the distance cutoff commute. -/
def memoryRipsFiltration_vertex_inclusion {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (hvertices : vertices ⊆ largerVertices) :
    memoryRipsFiltration vertices encode ⟶
      memoryRipsFiltration largerVertices encode :=
  { app := fun scale =>
      homOfLE (memoryRipsComplex_mono_vertices encode scale hvertices)
    naturality := by
      intro r s f
      exact Subsingleton.elim _ _ }

/-- Vertex-inclusion maps compose exactly: batching two finite vertex-set
extensions or applying them successively gives the same filtration morphism. -/
theorem memoryRipsFiltration_vertex_inclusion_comp {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X]
    {vertices middleVertices largerVertices : Finset V}
    (encode : V → X) (h₁ : vertices ⊆ middleVertices)
    (h₂ : middleVertices ⊆ largerVertices) :
    memoryRipsFiltration_vertex_inclusion encode
        (Finset.Subset.trans h₁ h₂) =
      memoryRipsFiltration_vertex_inclusion encode h₁ ≫
        memoryRipsFiltration_vertex_inclusion encode h₂ := by
  apply NatTrans.ext
  funext scale
  exact Subsingleton.elim _ _

@[simp] theorem memoryRipsFiltration_obj {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    (scale : ℝ≥0) :
    (memoryRipsFiltration vertices encode).obj scale =
      memoryRipsComplex vertices encode scale := rfl

/-- The poset of nonempty faces in a Rips complex, ordered by inclusion. -/
local notation "memoryRipsFacePoset" vertices:arg encode:arg scale:arg =>
  {σ : Finset _ // σ ∈ memoryRipsComplex vertices encode scale}

/-- Increasing the scale includes the old face poset in the new one. -/
def memoryRipsFacePosetMap {V : Type u} {X : Type v} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {r s : ℝ≥0} (hrs : r ≤ s) :
    memoryRipsFacePoset vertices encode r →o
      memoryRipsFacePoset vertices encode s where
  toFun σ := ⟨σ.1, memoryRipsComplex_mono vertices encode hrs σ.2⟩
  monotone' := by
    intro σ τ hστ
    exact hστ

/-- Growing the vertex set induces an order-preserving inclusion of the old
Rips faces into the new face poset at each fixed scale. -/
def memoryRipsFacePosetVertexMap {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (hvertices : vertices ⊆ largerVertices)
    (scale : ℝ≥0) :
    memoryRipsFacePoset vertices encode scale →o
      memoryRipsFacePoset largerVertices encode scale where
  toFun σ := ⟨σ.1,
    memoryRipsComplex_mono_vertices encode scale hvertices σ.2⟩
  monotone' := by
    intro σ τ hστ
    exact hστ

/-- A uniformly perturbed encoding induces an order-preserving map between
the corresponding Rips face posets after increasing the scale by `2ε`. -/
def memoryRipsFacePosetMap_encode_perturbation {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ))
    (r : ℝ≥0) :
    memoryRipsFacePoset vertices encode r →o
      memoryRipsFacePoset vertices other (r + 2 * ε) where
  toFun σ := ⟨σ.1,
    memoryRipsComplex_mono_encode_perturbation
      (r := r) (ε := ε) vertices encode other hclose σ.2⟩
  monotone' := by
    intro σ τ hστ
    exact hστ

/-- The two order maps induced by an `ε`-close pair of encodings compose to
the ordinary scale inclusion at the combined `4ε` shift. -/
theorem memoryRipsFacePosetMap_encode_perturbation_roundTrip
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (r ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    OrderHom.comp
      (memoryRipsFacePosetMap_encode_perturbation
        vertices other encode ε
        (fun x hx => by simpa [dist_comm] using hclose x hx) (r + 2 * ε))
      (memoryRipsFacePosetMap_encode_perturbation
        vertices encode other ε hclose r) =
    memoryRipsFacePosetMap vertices encode
      (show r ≤ (r + 2 * ε) + 2 * ε from by
        exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
          (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity))) := by
  apply OrderHom.ext
  funext σ
  apply Subtype.ext
  rfl

/-- The canonical maximal face in the Rips face poset once the scale reaches
the point-cloud diameter. This named object is shared by the terminal-object
and nerve-connectedness constructions. -/
def memoryRipsFacePosetTop {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {scale : ℝ≥0} (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    memoryRipsFacePoset vertices encode scale :=
  ⟨vertices,
    (memoryRipsComplex_faces_of_diameter_le vertices encode hscale vertices).2
      ⟨hvertices, Finset.Subset.rfl⟩⟩

/-- Every Rips face lies below the canonical full-vertex face once the
distance cutoff reaches the point-cloud diameter. -/
theorem memoryRipsFacePoset_le_top {V X : Type*} [DecidableEq V]
    [PseudoMetricSpace X] (vertices : Finset V) (encode : V → X)
    {scale : ℝ≥0} (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale)
    (σ : memoryRipsFacePoset vertices encode scale) :
    σ ≤ memoryRipsFacePosetTop vertices encode hvertices hscale := by
  change σ.1 ⊆ vertices
  exact σ.2.2.1

/-- If the finite point cloud is nonempty, its full vertex set is a terminal
object in the preorder category of Rips faces at every scale at least the
diameter. This is the categorical cone point in the face-poset nerve. -/
theorem memoryRipsFacePoset_terminal_of_diameter_le {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    ∃ top : memoryRipsFacePoset vertices encode scale,
      Nonempty (Limits.IsTerminal top) := by
  let top := memoryRipsFacePosetTop vertices encode hvertices hscale
  have hle : ∀ σ : memoryRipsFacePoset vertices encode scale, σ ≤ top :=
    fun σ => memoryRipsFacePoset_le_top vertices encode hvertices hscale σ
  let arrows : ∀ σ : memoryRipsFacePoset vertices encode scale, σ ⟶ top :=
    fun σ => homOfLE (hle σ)
  have uniq : ∀ (σ : memoryRipsFacePoset vertices encode scale) (f : σ ⟶ top),
      f = arrows σ := by
    intro σ f
    exact Subsingleton.elim _ _
  have hterm : Limits.IsTerminal top := Limits.IsTerminal.ofUniqueHom arrows uniq
  exact ⟨top, ⟨hterm⟩⟩

/-- At any scale at least the point-cloud diameter, the nerve of the Rips
face poset is connected. Every face has an inclusion edge to the full
vertex-set face, which supplies a common path in the nerve. This establishes
degree-zero connectedness for the barycentric model; it does not assert a
geometric realization equivalence or compute higher homology. -/
theorem memoryRipsFaceNerve_isConnected_of_diameter_le {V X : Type*}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    (PartOrd.nerveFunctor.obj
      (PartOrd.of (memoryRipsFacePoset vertices encode scale))).IsConnected := by
  let C := memoryRipsFacePoset vertices encode scale
  let top : C := memoryRipsFacePosetTop vertices encode hvertices hscale
  have htop : ∀ x : C, x ≤ top :=
    fun x => memoryRipsFacePoset_le_top vertices encode hvertices hscale x
  let Xn : SSet := (PartOrd.nerveFunctor.obj (PartOrd.of C))
  have hconn : SSet.IsConnected Xn := by
    apply (SSet.isConnected_iff Xn).2
    refine ⟨?_, ?_⟩
    · change Subsingleton (SSet.π₀ Xn)
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
      have hx : SSet.π₀.mk x =
          SSet.π₀.mk (CategoryTheory.nerveEquiv.symm top) := by
        have hround : x = CategoryTheory.nerveEquiv.symm (CategoryTheory.nerveEquiv x) :=
          (CategoryTheory.nerveEquiv.left_inv x).symm
        exact (congrArg SSet.π₀.mk hround).trans (SSet.π₀.sound
          (CategoryTheory.nerve.edgeMk (homOfLE (htop (CategoryTheory.nerveEquiv x)))))
      have hy : SSet.π₀.mk y =
          SSet.π₀.mk (CategoryTheory.nerveEquiv.symm top) := by
        have hround : y = CategoryTheory.nerveEquiv.symm (CategoryTheory.nerveEquiv y) :=
          (CategoryTheory.nerveEquiv.left_inv y).symm
        exact (congrArg SSet.π₀.mk hround).trans (SSet.π₀.sound
          (CategoryTheory.nerve.edgeMk (homOfLE (htop (CategoryTheory.nerveEquiv y)))))
      exact hx.trans hy.symm
    · change Nonempty (Xn.obj (Opposite.op (SimplexCategory.mk 0)))
      exact ⟨CategoryTheory.nerveEquiv.symm top⟩
  simpa [Xn, C] using hconn

/-- For a nonempty point cloud, the degree-zero homology of the large-scale
Rips face-poset nerve augments isomorphically to the coefficient group. This
is the precise `H₀` consequence of connectedness in the chosen barycentric
model. -/
theorem memoryRipsFaceNerve_homology_zero_augmentation_isIso {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    IsIso ((PartOrd.nerveFunctor.obj
      (PartOrd.of (memoryRipsFacePoset vertices encode scale))).homology₀ε
        (AddCommGrpCat.of (ULift.{max u v} ℤ))) := by
  letI : (PartOrd.nerveFunctor.obj
      (PartOrd.of (memoryRipsFacePoset vertices encode scale))).IsConnected :=
    memoryRipsFaceNerve_isConnected_of_diameter_le vertices encode hvertices hscale
  infer_instance

/-- The Rips face posets form a diagram in Mathlib's category of partial
orders. The arrows are the actual inclusion maps between face carriers. -/
def memoryRipsFacePosetDiagram {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) : ℝ≥0 ⥤ PartOrd.{u} where
  obj scale := PartOrd.of (memoryRipsFacePoset vertices encode scale)
  map f := PartOrd.ofHom
    (memoryRipsFacePosetMap vertices encode (leOfHom f))
  map_id scale := by
    apply PartOrd.ext
    intro σ
    rfl
  map_comp f g := by
    apply PartOrd.ext
    intro σ
    rfl

/-- Uniform perturbations induce a natural transformation between the
face-poset diagrams after the `2ε` scale shift. -/
def memoryRipsFacePosetDiagram_encode_perturbation {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    memoryRipsFacePosetDiagram vertices encode ⟶
      memoryRipsScaleShift ε ⋙ memoryRipsFacePosetDiagram vertices other :=
  { app := fun r => PartOrd.ofHom
      (memoryRipsFacePosetMap_encode_perturbation
        vertices encode other ε hclose r)
    naturality := by
      intro r s f
      apply PartOrd.ext
      intro σ
      rfl }

/-- The scale-indexed face-poset diagrams are naturally related under vertex
inclusion; insertion commutes with every scale transition. -/
def memoryRipsFacePosetDiagram_vertex_inclusion {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] {vertices largerVertices : Finset V}
    (encode : V → X) (hvertices : vertices ⊆ largerVertices) :
    memoryRipsFacePosetDiagram vertices encode ⟶
      memoryRipsFacePosetDiagram largerVertices encode :=
  { app := fun scale => PartOrd.ofHom
      (memoryRipsFacePosetVertexMap encode hvertices scale)
    naturality := by
      intro r s f
      apply PartOrd.ext
      intro σ
      rfl }

/-- Face-poset update maps are coherent under successive vertex inclusions.
Thus the barycentric persistence input does not depend on how a finite
vertex-set inclusion is factored into stages. -/
theorem memoryRipsFacePosetDiagram_vertex_inclusion_comp
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    {vertices middleVertices largerVertices : Finset V}
    (encode : V → X) (h₁ : vertices ⊆ middleVertices)
    (h₂ : middleVertices ⊆ largerVertices) :
    memoryRipsFacePosetDiagram_vertex_inclusion encode
        (Finset.Subset.trans h₁ h₂) =
      memoryRipsFacePosetDiagram_vertex_inclusion encode h₁ ≫
        memoryRipsFacePosetDiagram_vertex_inclusion encode h₂ := by
  apply NatTrans.ext
  funext scale
  apply PartOrd.ext
  intro σ
  rfl

/-- Every filtration map between scales at least the point-cloud diameter is
an isomorphism in `PartOrd`. This identifies the actual diagram arrow, not
only an abstract equivalence between its endpoint carriers. -/
theorem memoryRipsFacePosetDiagram_map_isIso {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) {r s : ℝ≥0} (f : r ⟶ s)
    (hr : memoryRipsDiameter vertices encode ≤ r) :
    IsIso ((memoryRipsFacePosetDiagram vertices encode).map f) := by
  let e := memoryRipsFacePosetOrderIso_of_diameter_le vertices encode hr
    (hr.trans (leOfHom f))
  change IsIso (PartOrd.ofHom
    (memoryRipsFacePosetMap vertices encode (leOfHom f)))
  have hmap : memoryRipsFacePosetMap vertices encode (leOfHom f) =
      (e : _ →o _) := by
    apply OrderHom.ext
    funext σ
    apply Subtype.ext
    rfl
  rw [hmap]
  exact (PartOrd.Iso.mk
    (α := PartOrd.of (memoryRipsFacePoset vertices encode r))
    (β := PartOrd.of (memoryRipsFacePoset vertices encode s)) e).isIso_hom

/-- The simplicial set obtained by taking the nerve of the Rips face poset
at each scale. This is the barycentric face-poset model, named explicitly to
keep it distinct from a chosen geometric realization. -/
def memoryRipsFaceNerveFiltration {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) : ℝ≥0 ⥤ SSet.{u} :=
  memoryRipsFacePosetDiagram vertices encode ⋙ PartOrd.nerveFunctor

/-- Simplicial homology of the scale-indexed Rips face-poset nerves, with
integer coefficients. Functoriality supplies the persistence maps. -/
noncomputable def memoryRipsFaceNerveHomology {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) (k : ℕ) : ℝ≥0 ⥤ AddCommGrpCat.{u} :=
  memoryRipsFaceNerveFiltration vertices encode ⋙
    SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k

/-- The point-cloud perturbation maps pass through the face-poset nerve and
induce a natural map between the corresponding integer homology persistence
modules. This is a persistence-module map; no interval decomposition or
bottleneck-distance theorem is asserted. -/
noncomputable def memoryRipsFaceNerveHomology_encode_perturbation
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ))
    (k : ℕ) :
    memoryRipsFaceNerveHomology vertices encode k ⟶
      memoryRipsScaleShift ε ⋙ memoryRipsFaceNerveHomology vertices other k :=
  Functor.whiskerRight
    (Functor.whiskerRight
      (memoryRipsFacePosetDiagram_encode_perturbation
        vertices encode other ε hclose)
      PartOrd.nerveFunctor)
    (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- At each scale the two perturbation-induced homology maps compose to the
homology map of the ordinary `4ε` filtration inclusion. This is the round-trip
law at the persistence-module level, before any barcode stability theorem. -/
theorem memoryRipsFaceNerveHomology_encode_perturbation_roundTrip
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (r ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ))
    (k : ℕ) :
    (PartOrd.nerveFunctor ⋙
        SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
      (PartOrd.ofHom (memoryRipsFacePosetMap_encode_perturbation
        vertices encode other ε hclose r)) ≫
    (PartOrd.nerveFunctor ⋙
        SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
      (PartOrd.ofHom (memoryRipsFacePosetMap_encode_perturbation
        vertices other encode ε
        (fun x hx => by simpa [dist_comm] using hclose x hx) (r + 2 * ε))) =
    (PartOrd.nerveFunctor ⋙
        SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
      (PartOrd.ofHom (memoryRipsFacePosetMap vertices encode
        (show r ≤ (r + 2 * ε) + 2 * ε from by
          exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
            (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity))))) := by
  rw [← Functor.map_comp]
  rw [← PartOrd.ofHom_comp]
  congr 1

/-- A two-sided interleaving of scale-indexed abelian-group persistence
modules. Each direction shifts scale by `2 * ε`; composing either pair of
maps agrees with the module's ordinary structure map across the combined
`4 * ε` shift. -/
def PersistenceInterleaving
    (F G : ℝ≥0 ⥤ AddCommGrpCat.{u}) (ε : ℝ≥0) : Type u :=
  { p : (F ⟶ memoryRipsScaleShift ε ⋙ G) × (G ⟶ memoryRipsScaleShift ε ⋙ F) //
    (∀ r : ℝ≥0,
      p.1.app r ≫ p.2.app (r + 2 * ε) =
        F.map (homOfLE (show r ≤ (r + 2 * ε) + 2 * ε from by
          exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
            (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity))))) ∧
    (∀ r : ℝ≥0,
      p.2.app r ≫ p.1.app (r + 2 * ε) =
        G.map (homOfLE (show r ≤ (r + 2 * ε) + 2 * ε from by
          exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
            (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity))))) }

/-- Pointwise `ε`-close encodings give an actual interleaving of their
integer homology persistence modules. The maps are induced by the face-poset
inclusions, and the two defining round-trip laws are the proved `4ε`
filtration inclusions. -/
noncomputable def memoryRipsFaceNerveHomology_perturbationInterleaving
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ))
    (k : ℕ) :
    PersistenceInterleaving
      (memoryRipsFaceNerveHomology vertices encode k)
      (memoryRipsFaceNerveHomology vertices other k) ε :=
    ⟨(memoryRipsFaceNerveHomology_encode_perturbation
        vertices encode other ε hclose k,
      memoryRipsFaceNerveHomology_encode_perturbation
        vertices other encode ε
        (fun x hx => by simpa [dist_comm] using hclose x hx) k),
      (fun r => by
        change (PartOrd.nerveFunctor ⋙
            SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
          (PartOrd.ofHom (memoryRipsFacePosetMap_encode_perturbation
            vertices encode other ε hclose r)) ≫
          (PartOrd.nerveFunctor ⋙
            SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
          (PartOrd.ofHom (memoryRipsFacePosetMap_encode_perturbation
            vertices other encode ε
            (fun x hx => by simpa [dist_comm] using hclose x hx) (r + 2 * ε))) =
          (PartOrd.nerveFunctor ⋙
            SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
          (PartOrd.ofHom (memoryRipsFacePosetMap vertices encode
            (show r ≤ (r + 2 * ε) + 2 * ε from by
              exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
                (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)))))
        exact memoryRipsFaceNerveHomology_encode_perturbation_roundTrip
          vertices encode other r ε hclose k),
      (fun r => by
        change (PartOrd.nerveFunctor ⋙
            SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
          (PartOrd.ofHom (memoryRipsFacePosetMap_encode_perturbation
            vertices other encode ε
            (fun x hx => by simpa [dist_comm] using hclose x hx) r)) ≫
          (PartOrd.nerveFunctor ⋙
            SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
          (PartOrd.ofHom (memoryRipsFacePosetMap_encode_perturbation
            vertices encode other ε hclose (r + 2 * ε))) =
          (PartOrd.nerveFunctor ⋙
            SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k).map
          (PartOrd.ofHom (memoryRipsFacePosetMap vertices other
            (show r ≤ (r + 2 * ε) + 2 * ε from by
              exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
                (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)))))
        exact memoryRipsFaceNerveHomology_encode_perturbation_roundTrip
          vertices other encode r ε
          (fun x hx => by simpa [dist_comm] using hclose x hx) k)⟩

/-- Vertex insertion induces a natural transformation between the full
integer homology persistence modules of the two face-poset nerves. This gives
the functorial homology update; it does not compute a barcode update. -/
noncomputable def memoryRipsFaceNerveHomology_vertex_inclusion
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    {vertices largerVertices : Finset V} (encode : V → X)
    (hvertices : vertices ⊆ largerVertices) (k : ℕ) :
    memoryRipsFaceNerveHomology vertices encode k ⟶
      memoryRipsFaceNerveHomology largerVertices encode k :=
  Functor.whiskerRight
    (Functor.whiskerRight
      (memoryRipsFacePosetDiagram_vertex_inclusion encode hvertices)
      PartOrd.nerveFunctor)
    (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- Homology update maps inherit the same staged-inclusion coherence by
functoriality of the face-poset nerve and simplicial homology. -/
theorem memoryRipsFaceNerveHomology_vertex_inclusion_comp
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    {vertices middleVertices largerVertices : Finset V}
    (encode : V → X) (h₁ : vertices ⊆ middleVertices)
    (h₂ : middleVertices ⊆ largerVertices) (k : ℕ) :
    memoryRipsFaceNerveHomology_vertex_inclusion encode
        (Finset.Subset.trans h₁ h₂) k =
      memoryRipsFaceNerveHomology_vertex_inclusion encode h₁ k ≫
        memoryRipsFaceNerveHomology_vertex_inclusion encode h₂ k := by
  unfold memoryRipsFaceNerveHomology_vertex_inclusion
  rw [memoryRipsFacePosetDiagram_vertex_inclusion_comp encode h₁ h₂]
  rw [Functor.whiskerRight_comp, Functor.whiskerRight_comp]
  rfl

/-- The simplicial-homology persistence maps in the tail beyond the point-cloud
diameter are isomorphisms, since both the face-poset nerve and homology are
functorial and the underlying face-poset filtration arrow is an isomorphism. -/
theorem memoryRipsFaceNerveHomology_map_isIso {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X] (vertices : Finset V)
    (encode : V → X) (k : ℕ) {r s : ℝ≥0} (f : r ⟶ s)
    (hr : memoryRipsDiameter vertices encode ≤ r) :
    IsIso ((memoryRipsFaceNerveHomology vertices encode k).map f) := by
  dsimp [memoryRipsFaceNerveHomology, memoryRipsFaceNerveFiltration]
  letI : IsIso ((memoryRipsFacePosetDiagram vertices encode).map f) :=
    memoryRipsFacePosetDiagram_map_isIso vertices encode f hr
  infer_instance

end PointCloud

variable (A : Agent.{u})

/-- A primitive agent transition recorded as a discrete bitemporal memory
relation. The input labels the relation and the emitted output supplies its
provenance witness. -/
def transitionMemoryRelation (s : A.State) (i : A.Input)
    (validFrom recordedAt : ℕ) :
    BitemporalRelation A.State A.Input A.Output :=
  BitemporalRelation.mk s i (A.step s i).1 validFrom none recordedAt none ⟨(A.step s i).2⟩

/-- Once a transition relation is valid and recorded, the memory system sees
it at all later world and knowledge times. -/
theorem transitionMemoryRelation_visibleAt (s : A.State) (i : A.Input)
    (validFrom recordedAt worldTime knowledgeTime : ℕ)
    (hvalid : validFrom ≤ worldTime) (hknown : recordedAt ≤ knowledgeTime) :
    visibleAt (transitionMemoryRelation A s i validFrom recordedAt)
      worldTime knowledgeTime := by
  change (validFrom ≤ worldTime ∧ beforeOptionalEnd none worldTime) ∧
    (recordedAt ≤ knowledgeTime ∧ beforeOptionalEnd none knowledgeTime)
  exact ⟨⟨hvalid, trivial⟩, ⟨hknown, trivial⟩⟩

/-- One recorded agent input, with separate world-validity and knowledge-time
intervals. The interval endpoints remain data so an event can later be
retracted without erasing its historical record. -/
def BitemporalAgentStep (A : Agent.{u}) : Type u :=
  (A.Input × ℕ × Option ℕ) × (ℕ × Option ℕ)

namespace BitemporalAgentStep
def input {A : Agent.{u}} (s : BitemporalAgentStep A) : A.Input := s.1.1
def validFrom {A : Agent.{u}} (s : BitemporalAgentStep A) : ℕ := s.1.2.1
def validUntil {A : Agent.{u}} (s : BitemporalAgentStep A) : Option ℕ := s.1.2.2
def recordedAt {A : Agent.{u}} (s : BitemporalAgentStep A) : ℕ := s.2.1
def retractedAt {A : Agent.{u}} (s : BitemporalAgentStep A) : Option ℕ := s.2.2
def mk {A : Agent.{u}} (input : A.Input) (validFrom : ℕ) (validUntil : Option ℕ)
    (recordedAt : ℕ) (retractedAt : Option ℕ) : BitemporalAgentStep A :=
  ((input, validFrom, validUntil), (recordedAt, retractedAt))
def withRetractedAt {A : Agent.{u}} (s : BitemporalAgentStep A)
    (r : Option ℕ) : BitemporalAgentStep A :=
  (s.1, (s.2.1, r))
end BitemporalAgentStep

/-- A bitemporal transition record with an explicit identity that survives
updates to its temporal metadata. -/
def IdentifiedBitemporalAgentStep (A : Agent.{u}) : Type u :=
  ℕ × BitemporalAgentStep A

namespace IdentifiedBitemporalAgentStep
def stableId {A : Agent.{u}} (s : IdentifiedBitemporalAgentStep A) : ℕ := s.1
def record {A : Agent.{u}} (s : IdentifiedBitemporalAgentStep A) : BitemporalAgentStep A := s.2
def withRecord {A : Agent.{u}} (s : IdentifiedBitemporalAgentStep A)
    (r : BitemporalAgentStep A) : IdentifiedBitemporalAgentStep A :=
  (s.1, r)
end IdentifiedBitemporalAgentStep

@[simp] theorem BitemporalAgentStep.withRetractedAt_input
    (s : BitemporalAgentStep A) (r : Option ℕ) :
    (s.withRetractedAt r).input = s.input := rfl

@[simp] theorem BitemporalAgentStep.withRetractedAt_validFrom
    (s : BitemporalAgentStep A) (r : Option ℕ) :
    (s.withRetractedAt r).validFrom = s.validFrom := rfl

@[simp] theorem BitemporalAgentStep.withRetractedAt_validUntil
    (s : BitemporalAgentStep A) (r : Option ℕ) :
    (s.withRetractedAt r).validUntil = s.validUntil := rfl

@[simp] theorem BitemporalAgentStep.withRetractedAt_recordedAt
    (s : BitemporalAgentStep A) (r : Option ℕ) :
    (s.withRetractedAt r).recordedAt = s.recordedAt := rfl

@[simp] theorem BitemporalAgentStep.withRetractedAt_retractedAt
    (s : BitemporalAgentStep A) (r : Option ℕ) :
    (s.withRetractedAt r).retractedAt = r := rfl

@[simp] theorem IdentifiedBitemporalAgentStep.withRecord_stableId
    (s : IdentifiedBitemporalAgentStep A) (r : BitemporalAgentStep A) :
    (s.withRecord r).stableId = s.stableId := rfl

@[simp] theorem IdentifiedBitemporalAgentStep.withRecord_record
    (s : IdentifiedBitemporalAgentStep A) (r : BitemporalAgentStep A) :
    (s.withRecord r).record = r := rfl

/-- An append-only ledger event either introduces an identified record or
retracts every currently live record carrying a chosen stable identity. -/
inductive BitemporalLedgerEvent (A : Agent.{u}) : Type u
  | append (entry : IdentifiedBitemporalAgentStep A)
  | retract (stableId retractionTime : ℕ)

instance BitemporalLedgerEvent.instInhabited (A : Agent.{u}) :
    Inhabited (BitemporalLedgerEvent A) :=
  ⟨.retract 0 0⟩

/-- An append is admissible when its identity has not appeared in the current
ledger; retractions do not introduce identities and are always admissible. -/
def BitemporalLedgerEventFresh
    (ledger : List (IdentifiedBitemporalAgentStep A)) :
    BitemporalLedgerEvent A → Prop
  | .append entry =>
      entry.stableId ∉ ledger.map IdentifiedBitemporalAgentStep.stableId
  | .retract _ _ => True

/-- Apply a retraction event to one record. A different identity is untouched;
an already retracted record keeps its original endpoint. -/
def retractIdentifiedBitemporalStep (entry : IdentifiedBitemporalAgentStep A)
    (stableId retractionTime : ℕ) : IdentifiedBitemporalAgentStep A :=
  if entry.stableId = stableId then
    if entry.record.retractedAt = none then
      entry.withRecord (entry.record.withRetractedAt (some retractionTime))
    else entry
  else entry

@[simp] theorem retractIdentifiedBitemporalStep_stableId
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ) :
    (retractIdentifiedBitemporalStep A entry stableId retractionTime).stableId =
      entry.stableId := by
  by_cases hid : entry.stableId = stableId <;>
    by_cases hlive : entry.record.retractedAt = none <;>
    simp [retractIdentifiedBitemporalStep, hid, hlive]

@[simp] theorem retractIdentifiedBitemporalStep_input
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ) :
    (retractIdentifiedBitemporalStep A entry stableId retractionTime).record.input =
      entry.record.input := by
  by_cases hid : entry.stableId = stableId <;>
    by_cases hlive : entry.record.retractedAt = none <;>
    simp [retractIdentifiedBitemporalStep, hid, hlive]

@[simp] theorem retractIdentifiedBitemporalStep_validFrom
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ) :
    (retractIdentifiedBitemporalStep A entry stableId retractionTime).record.validFrom =
      entry.record.validFrom := by
  by_cases hid : entry.stableId = stableId <;>
    by_cases hlive : entry.record.retractedAt = none <;>
    simp [retractIdentifiedBitemporalStep, hid, hlive]

@[simp] theorem retractIdentifiedBitemporalStep_validUntil
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ) :
    (retractIdentifiedBitemporalStep A entry stableId retractionTime).record.validUntil =
      entry.record.validUntil := by
  by_cases hid : entry.stableId = stableId <;>
    by_cases hlive : entry.record.retractedAt = none <;>
    simp [retractIdentifiedBitemporalStep, hid, hlive]

@[simp] theorem retractIdentifiedBitemporalStep_recordedAt
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ) :
    (retractIdentifiedBitemporalStep A entry stableId retractionTime).record.recordedAt =
      entry.record.recordedAt := by
  by_cases hid : entry.stableId = stableId <;>
    by_cases hlive : entry.record.retractedAt = none <;>
    simp [retractIdentifiedBitemporalStep, hid, hlive]

@[simp] theorem retractIdentifiedBitemporalStep_of_other_id
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ)
    (hid : entry.stableId ≠ stableId) :
    retractIdentifiedBitemporalStep A entry stableId retractionTime = entry := by
  simp [retractIdentifiedBitemporalStep, hid]

@[simp] theorem retractIdentifiedBitemporalStep_of_live_id
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ)
    (hid : entry.stableId = stableId) (hlive : entry.record.retractedAt = none) :
    retractIdentifiedBitemporalStep A entry stableId retractionTime =
      entry.withRecord (entry.record.withRetractedAt (some retractionTime)) := by
  simp [retractIdentifiedBitemporalStep, hid, hlive]

/-- Replaying the same retraction event is idempotent; in particular, it can
never move a record's retraction endpoint forward. -/
theorem retractIdentifiedBitemporalStep_idempotent
    (entry : IdentifiedBitemporalAgentStep A) (stableId retractionTime : ℕ) :
    retractIdentifiedBitemporalStep A
        (retractIdentifiedBitemporalStep A entry stableId retractionTime)
        stableId retractionTime =
      retractIdentifiedBitemporalStep A entry stableId retractionTime := by
  by_cases hid : entry.stableId = stableId
  · by_cases hlive : entry.record.retractedAt = none
    · simp [retractIdentifiedBitemporalStep, hid, hlive]
    · simp [retractIdentifiedBitemporalStep, hid, hlive]
  · simp [retractIdentifiedBitemporalStep, hid]


/-- Execute one identified-ledger event. Retraction changes temporal metadata
in place while preserving list positions and stable identities. -/
def applyBitemporalLedgerEvent (ledger : List (IdentifiedBitemporalAgentStep A)) :
    BitemporalLedgerEvent A → List (IdentifiedBitemporalAgentStep A)
  | .append entry => ledger ++ [entry]
  | .retract stableId retractionTime =>
      ledger.map (fun entry => retractIdentifiedBitemporalStep A entry stableId retractionTime)

/-- A ledger has unique stable identities when the sequence of its record IDs
contains no duplicates. -/
def BitemporalLedgerHasUniqueStableIds
    (ledger : List (IdentifiedBitemporalAgentStep A)) : Prop :=
  (ledger.map IdentifiedBitemporalAgentStep.stableId).Nodup

/-- Retraction changes temporal metadata but leaves the ledger's identity
sequence exactly unchanged. -/
theorem applyBitemporalLedgerEvent_retract_ids
    (ledger : List (IdentifiedBitemporalAgentStep A)) (stableId retractionTime : ℕ) :
    (applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime)).map
        IdentifiedBitemporalAgentStep.stableId =
      ledger.map IdentifiedBitemporalAgentStep.stableId := by
  induction ledger with
  | nil => rfl
  | cons entry rest ih =>
      simp [applyBitemporalLedgerEvent]

/-- Appending an event extends the identity sequence by exactly its new ID. -/
theorem applyBitemporalLedgerEvent_append_ids
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (entry : IdentifiedBitemporalAgentStep A) :
    (applyBitemporalLedgerEvent A ledger (.append entry)).map
        IdentifiedBitemporalAgentStep.stableId =
      ledger.map IdentifiedBitemporalAgentStep.stableId ++ [entry.stableId] := by
  simp [applyBitemporalLedgerEvent]

/-- Retraction preserves uniqueness of the ledger's stable identities because
it leaves the entire ID sequence unchanged. -/
theorem applyBitemporalLedgerEvent_retract_preserves_unique_ids
    (ledger : List (IdentifiedBitemporalAgentStep A)) (stableId retractionTime : ℕ)
    (hunique : BitemporalLedgerHasUniqueStableIds A ledger) :
    BitemporalLedgerHasUniqueStableIds A
      (applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime)) := by
  unfold BitemporalLedgerHasUniqueStableIds at *
  rw [applyBitemporalLedgerEvent_retract_ids]
  exact hunique

/-- Appending a record preserves unique IDs exactly when its ID is fresh
among the current ledger entries. -/
theorem applyBitemporalLedgerEvent_append_preserves_unique_ids
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (entry : IdentifiedBitemporalAgentStep A)
    (hunique : BitemporalLedgerHasUniqueStableIds A ledger)
    (hfresh : entry.stableId ∉ ledger.map IdentifiedBitemporalAgentStep.stableId) :
    BitemporalLedgerHasUniqueStableIds A
      (applyBitemporalLedgerEvent A ledger (.append entry)) := by
  unfold BitemporalLedgerHasUniqueStableIds at *
  rw [applyBitemporalLedgerEvent_append_ids]
  exact List.nodup_append'.2 ⟨hunique, by simp, by
    simp only [List.disjoint_iff_ne]
    intro id hid other hother
    simp only [List.mem_singleton] at hother
    subst other
    intro heq
    apply hfresh
    rw [← heq]
    exact hid⟩

/-- Every admissible append/retract event preserves uniqueness of stable IDs
when the input ledger already has unique IDs. -/
theorem applyBitemporalLedgerEvent_preserves_unique_ids
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (event : BitemporalLedgerEvent A)
    (hunique : BitemporalLedgerHasUniqueStableIds A ledger)
    (hfresh : BitemporalLedgerEventFresh A ledger event) :
    BitemporalLedgerHasUniqueStableIds A (applyBitemporalLedgerEvent A ledger event) := by
  cases event with
  | append entry =>
      exact applyBitemporalLedgerEvent_append_preserves_unique_ids A ledger entry
        hunique hfresh
  | retract stableId retractionTime =>
      exact applyBitemporalLedgerEvent_retract_preserves_unique_ids A ledger
        stableId retractionTime hunique

/-- Retraction preserves the number and order of ledger entries. -/
theorem applyBitemporalLedgerEvent_retract_length
    (ledger : List (IdentifiedBitemporalAgentStep A)) (stableId retractionTime : ℕ) :
    (applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime)).length =
      ledger.length := by
  simp [applyBitemporalLedgerEvent]

/-- Appending an event adds exactly one identified ledger entry. -/
theorem applyBitemporalLedgerEvent_append_length
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (entry : IdentifiedBitemporalAgentStep A) :
    (applyBitemporalLedgerEvent A ledger (.append entry)).length = ledger.length + 1 := by
  simp [applyBitemporalLedgerEvent]

/-- Applying the same retraction event twice has the same result as applying
it once to the whole ledger. -/
theorem applyBitemporalLedgerEvent_retract_idempotent
    (ledger : List (IdentifiedBitemporalAgentStep A)) (stableId retractionTime : ℕ) :
    applyBitemporalLedgerEvent A
        (applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime))
        (.retract stableId retractionTime) =
      applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime) := by
  induction ledger with
  | nil => rfl
  | cons entry rest ih =>
      simp only [applyBitemporalLedgerEvent, List.map_cons]
      rw [retractIdentifiedBitemporalStep_idempotent]
      apply congrArg (List.cons
        (retractIdentifiedBitemporalStep A entry stableId retractionTime))
      rw [List.map_map]
      apply congrArg (fun f => List.map f rest)
      funext item
      exact retractIdentifiedBitemporalStep_idempotent A item stableId retractionTime

/-- A finite event-stream prefix is obtained by replaying each event exactly
once, in its original order, from the supplied initial ledger. -/
def bitemporalLedgerEventPrefix (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A) : ℕ → List (IdentifiedBitemporalAgentStep A)
  | 0 => initial
  | n + 1 => applyBitemporalLedgerEvent A
      (bitemporalLedgerEventPrefix initial events n) (events n)

/-- Advancing an event-stream prefix applies precisely the next event. -/
theorem bitemporalLedgerEventPrefix_succ
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A) (n : ℕ) :
    bitemporalLedgerEventPrefix A initial events (n + 1) =
      applyBitemporalLedgerEvent A (bitemporalLedgerEventPrefix A initial events n)
        (events n) := rfl

/-- Event replay preserves unique IDs at every finite prefix when every
append uses an identity fresh at the prefix where it is applied. -/
theorem bitemporalLedgerEventPrefix_hasUniqueStableIds
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (hinitial : BitemporalLedgerHasUniqueStableIds A initial)
    (hfresh : ∀ n, BitemporalLedgerEventFresh A
      (bitemporalLedgerEventPrefix A initial events n) (events n)) :
    ∀ n, BitemporalLedgerHasUniqueStableIds A
      (bitemporalLedgerEventPrefix A initial events n) := by
  intro n
  induction n with
  | zero => exact hinitial
  | succ n ih =>
      rw [bitemporalLedgerEventPrefix_succ]
      exact applyBitemporalLedgerEvent_preserves_unique_ids A
        (bitemporalLedgerEventPrefix A initial events n) (events n) ih (hfresh n)

/-- Deterministic replay of a finite list of identified ledger events from a
starting ledger. -/
def replayBitemporalLedgerEvents
    (initial : List (IdentifiedBitemporalAgentStep A))
    (log : List (BitemporalLedgerEvent A)) :
    List (IdentifiedBitemporalAgentStep A) :=
  log.foldl (applyBitemporalLedgerEvent A) initial

@[simp] theorem replayBitemporalLedgerEvents_nil
    (initial : List (IdentifiedBitemporalAgentStep A)) :
    replayBitemporalLedgerEvents A initial [] = initial := rfl

theorem replayBitemporalLedgerEvents_append
    (initial : List (IdentifiedBitemporalAgentStep A))
    (log₁ log₂ : List (BitemporalLedgerEvent A)) :
    replayBitemporalLedgerEvents A initial (log₁ ++ log₂) =
      replayBitemporalLedgerEvents A
        (replayBitemporalLedgerEvents A initial log₁) log₂ := by
  simp [replayBitemporalLedgerEvents, List.foldl_append]

/-- Finite prefixes of an event stream coincide with deterministic finite-log
replay of the corresponding `List.ofFn` event sequence. -/
theorem bitemporalLedgerEventPrefix_eq_replay_ofFn
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A) (n : ℕ) :
    bitemporalLedgerEventPrefix A initial events n =
      replayBitemporalLedgerEvents A initial
        (List.ofFn (fun i : Fin n => events i.val)) := by
  induction n with
  | zero =>
      simp [bitemporalLedgerEventPrefix, replayBitemporalLedgerEvents]
  | succ n ih =>
      rw [bitemporalLedgerEventPrefix_succ, List.ofFn_succ',
        List.concat_eq_append, replayBitemporalLedgerEvents_append]
      simp only [Fin.val_castSucc, Fin.val_last, ← ih]
      rfl

/-- Stepwise freshness of a finite event log: every append introduces a stable
identity absent from the ledger produced by all preceding events. -/
def BitemporalLedgerLogFresh
    (initial : List (IdentifiedBitemporalAgentStep A)) :
    List (BitemporalLedgerEvent A) → Prop
  | [] => True
  | event :: rest =>
      BitemporalLedgerEventFresh A initial event ∧
        BitemporalLedgerLogFresh (applyBitemporalLedgerEvent A initial event) rest

/-- Replaying a fresh finite event log from a unique-ID ledger preserves
uniqueness of all stable identities. -/
theorem replayBitemporalLedgerEvents_preserves_unique_ids
    (initial : List (IdentifiedBitemporalAgentStep A))
    (log : List (BitemporalLedgerEvent A))
    (hunique : BitemporalLedgerHasUniqueStableIds A initial)
    (hfresh : BitemporalLedgerLogFresh A initial log) :
    BitemporalLedgerHasUniqueStableIds A
      (replayBitemporalLedgerEvents A initial log) := by
  induction log generalizing initial with
  | nil => exact hunique
  | cons event rest ih =>
      rcases hfresh with ⟨hstep, hrest⟩
      exact ih (applyBitemporalLedgerEvent A initial event)
        (applyBitemporalLedgerEvent_preserves_unique_ids A initial event hunique hstep)
        hrest

/-- Retracting by stable ID leaves every entry's identity, input, world-validity
interval, and recording timestamp unchanged. -/
theorem applyBitemporalLedgerEvent_retract_preserves_world_data
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (targetId retractionTime : ℕ) :
    (applyBitemporalLedgerEvent A ledger (.retract targetId retractionTime)).map
        (fun entry =>
          (entry.stableId, entry.record.input, entry.record.validFrom,
            entry.record.validUntil, entry.record.recordedAt)) =
      ledger.map
        (fun entry =>
          (entry.stableId, entry.record.input, entry.record.validFrom,
            entry.record.validUntil, entry.record.recordedAt)) := by
  induction ledger with
  | nil => rfl
  | cons entry rest ih =>
      simp only [applyBitemporalLedgerEvent, List.map_cons,
        retractIdentifiedBitemporalStep_stableId,
        retractIdentifiedBitemporalStep_input,
        retractIdentifiedBitemporalStep_validFrom,
        retractIdentifiedBitemporalStep_validUntil,
        retractIdentifiedBitemporalStep_recordedAt]
      exact congrArg (List.cons _) ih

/-- Replaying a finite log consisting solely of retraction events preserves the
entire sequence of stable identities. -/
theorem replayBitemporalLedgerEvents_retract_preserves_stableIds
    (initial : List (IdentifiedBitemporalAgentStep A))
    (log : List (BitemporalLedgerEvent A))
    (hretract : ∀ event ∈ log, ∃ targetId retractionTime,
      event = .retract targetId retractionTime) :
    (replayBitemporalLedgerEvents A initial log).map
        IdentifiedBitemporalAgentStep.stableId =
      initial.map IdentifiedBitemporalAgentStep.stableId := by
  induction log generalizing initial with
  | nil => rfl
  | cons event rest ih =>
      obtain ⟨targetId, retractionTime, rfl⟩ := hretract event (List.mem_cons_self ..)
      rw [replayBitemporalLedgerEvents]
      change (List.foldl (applyBitemporalLedgerEvent A)
        (applyBitemporalLedgerEvent A initial (.retract targetId retractionTime)) rest).map
          IdentifiedBitemporalAgentStep.stableId =
        initial.map IdentifiedBitemporalAgentStep.stableId
      rw [show List.foldl (applyBitemporalLedgerEvent A)
            (applyBitemporalLedgerEvent A initial (.retract targetId retractionTime)) rest =
          replayBitemporalLedgerEvents A
            (applyBitemporalLedgerEvent A initial (.retract targetId retractionTime)) rest
        from rfl]
      rw [ih (applyBitemporalLedgerEvent A initial (.retract targetId retractionTime))
        (fun e he => hretract e (List.mem_cons_of_mem _ he))]
      exact applyBitemporalLedgerEvent_retract_ids A initial targetId retractionTime

/-- Record a retraction for an unretracted agent step. Requiring an empty
retraction endpoint makes this a one-time update: a later write cannot move
an existing endpoint forward and make a previously hidden record visible
again. -/
def retractBitemporalAgentStep (record : BitemporalAgentStep A)
    (retractionTime : ℕ) (_hunretracted : record.retractedAt = none) :
    BitemporalAgentStep A :=
  record.withRetractedAt (some retractionTime)

/-- Retraction preserves the input label and world-validity interval. -/
theorem retractBitemporalAgentStep_preserves_world_data
    (record : BitemporalAgentStep A) (retractionTime : ℕ)
    (hunretracted : record.retractedAt = none) :
    (retractBitemporalAgentStep A record retractionTime hunretracted).input =
        record.input ∧
      (retractBitemporalAgentStep A record retractionTime hunretracted).validFrom =
        record.validFrom ∧
      (retractBitemporalAgentStep A record retractionTime hunretracted).validUntil =
        record.validUntil := by
  exact ⟨rfl, rfl, rfl⟩

/-- Retract each currently live entry of a finite bitemporal ledger at one
knowledge time. The precondition prevents this operation from moving any
existing retraction endpoint forward. -/
def retractBitemporalLedger (ledger : List (BitemporalAgentStep A))
    (retractionTime : ℕ)
    (_hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none) :
    List (BitemporalAgentStep A) :=
  ledger.map (fun record =>
    if record.retractedAt = none then record.withRetractedAt (some retractionTime) else record)

/-- Every entry in the retracted ledger carries the chosen retraction time. -/
theorem retractBitemporalLedger_mem_retractedAt
    (ledger : List (BitemporalAgentStep A)) (retractionTime : ℕ)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    {record : BitemporalAgentStep A}
    (hrecord : record ∈ retractBitemporalLedger A ledger retractionTime hunretracted) :
    record.retractedAt = some retractionTime := by
  rcases List.mem_map.mp hrecord with ⟨oldRecord, hold, hrecordEq⟩
  subst record
  have hlive := hunretracted oldRecord hold
  simp [hlive]

/-- The unconstrained record assigned to a primitive input when lifting an
ordinary execution trace into the existential bitemporal trace relation. Its
world-validity and knowledge intervals begin at zero and have no upper end. -/
def unboundedBitemporalAgentStep (input : A.Input) : BitemporalAgentStep A :=
  BitemporalAgentStep.mk input 0 none 0 none

/-- The canonical provenance-bearing relation generated by one actual agent
transition and its bitemporal interval data. -/
def bitemporalAgentStepRelation (A : Agent.{u}) (source : A.State)
    (record : BitemporalAgentStep A) :
    BitemporalRelation A.State A.Input A.Output :=
  BitemporalRelation.mk source record.input (A.step source record.input).1
    record.validFrom record.validUntil record.recordedAt record.retractedAt
    ⟨(A.step source record.input).2⟩

/-- Recording a retraction can only remove visibility: a record visible after
the cutoff was also visible before its retraction endpoint was written. -/
theorem bitemporalAgentStepRelation_visibleAt_retract_implies
    (source : A.State) (record : BitemporalAgentStep A)
    (retractionTime worldTime knowledgeTime : ℕ)
    (hunretracted : record.retractedAt = none)
    (hvisible : visibleAt
      (bitemporalAgentStepRelation A source
        (retractBitemporalAgentStep A record retractionTime hunretracted))
      worldTime knowledgeTime) :
    visibleAt (bitemporalAgentStepRelation A source record)
      worldTime knowledgeTime := by
  simp only [bitemporalAgentStepRelation, retractBitemporalAgentStep,
    visibleAt, worldValidAt, knownAt, beforeOptionalEnd] at hvisible ⊢
  rcases hvisible with ⟨hworld, hrecorded, _⟩
  exact ⟨hworld, hrecorded, by simp [hunretracted]⟩

/-- An identified-record retraction preserves the underlying input and can
only reduce query visibility. This statement remains true for a different
stable ID and for records that were already retracted. -/
theorem retractIdentifiedBitemporalStep_visibleAt_implies
    (source : A.State) (entry : IdentifiedBitemporalAgentStep A)
    (stableId retractionTime worldTime knowledgeTime : ℕ)
    (hvisible : visibleAt (bitemporalAgentStepRelation A source
      (retractIdentifiedBitemporalStep A entry stableId retractionTime).record)
      worldTime knowledgeTime) :
    visibleAt (bitemporalAgentStepRelation A source entry.record)
      worldTime knowledgeTime := by
  by_cases hid : entry.stableId = stableId
  · by_cases hlive : entry.record.retractedAt = none
    · have hvisible' : visibleAt (bitemporalAgentStepRelation A source
          (retractBitemporalAgentStep A entry.record retractionTime hlive))
          worldTime knowledgeTime := by
        simpa [retractIdentifiedBitemporalStep, hid, hlive,
          retractBitemporalAgentStep] using hvisible
      exact bitemporalAgentStepRelation_visibleAt_retract_implies A source entry.record
        retractionTime worldTime knowledgeTime hlive hvisible'
    · simpa [retractIdentifiedBitemporalStep, hid, hlive] using hvisible
  · simpa [retractIdentifiedBitemporalStep, hid] using hvisible

/-- The canonical unbounded record for an input is visible at every query
time. -/
theorem unboundedBitemporalAgentStep_visibleAt (source : A.State)
    (input : A.Input) (worldTime knowledgeTime : ℕ) :
    visibleAt (bitemporalAgentStepRelation A source
      (unboundedBitemporalAgentStep A input)) worldTime knowledgeTime := by
  exact ⟨⟨Nat.zero_le _, trivial⟩, ⟨Nat.zero_le _, trivial⟩⟩

/-- A record remains visible in a historical knowledge query before its
recorded retraction. The world-validity and recorded-at hypotheses are kept
explicit; retraction changes only the upper endpoint of knowledge validity. -/
theorem retractedBitemporalAgentStep_visible_before
    (source : A.State) (record : BitemporalAgentStep A)
    (retractionTime worldTime knowledgeTime : ℕ)
    (hunretracted : record.retractedAt = none)
    (hworld : worldValidAt
      (bitemporalAgentStepRelation A source record) worldTime)
    (hrecorded : record.recordedAt ≤ knowledgeTime)
    (hbefore : knowledgeTime < retractionTime) :
    visibleAt
      (bitemporalAgentStepRelation A source
        (retractBitemporalAgentStep A record retractionTime hunretracted))
      worldTime knowledgeTime := by
  change worldValidAt (bitemporalAgentStepRelation A source record) worldTime ∧
    (record.recordedAt ≤ knowledgeTime ∧ knowledgeTime < retractionTime)
  exact ⟨hworld, hrecorded, hbefore⟩

/-- At the retraction time itself and thereafter, the updated transition is
not visible, matching the half-open knowledge interval convention. -/
theorem retractedBitemporalAgentStep_not_visible_at_or_after
    (source : A.State) (record : BitemporalAgentStep A)
    (retractionTime worldTime knowledgeTime : ℕ)
    (hunretracted : record.retractedAt = none)
    (hafter : retractionTime ≤ knowledgeTime) :
    ¬ visibleAt
      (bitemporalAgentStepRelation A source
        (retractBitemporalAgentStep A record retractionTime hunretracted))
      worldTime knowledgeTime := by
  apply not_visible_after_recorded_retraction
    (bitemporalAgentStepRelation A source
      (retractBitemporalAgentStep A record retractionTime hunretracted))
      worldTime knowledgeTime retractionTime
  · rfl
  · exact hafter

/-- An identified live entry matching the retracted ID remains visible in
historical knowledge queries strictly before the retraction time. -/
theorem retractIdentifiedBitemporalStep_visible_before
    (source : A.State) (entry : IdentifiedBitemporalAgentStep A)
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hid : entry.stableId = targetId)
    (hunretracted : entry.record.retractedAt = none)
    (hworld : worldValidAt
      (bitemporalAgentStepRelation A source entry.record) worldTime)
    (hrecorded : entry.record.recordedAt ≤ knowledgeTime)
    (hbefore : knowledgeTime < retractionTime) :
    visibleAt
      (bitemporalAgentStepRelation A source
        (retractIdentifiedBitemporalStep A entry targetId retractionTime).record)
      worldTime knowledgeTime := by
  simpa [retractIdentifiedBitemporalStep, hid, hunretracted,
    retractBitemporalAgentStep] using
    (retractedBitemporalAgentStep_visible_before A source entry.record
      retractionTime worldTime knowledgeTime hunretracted hworld hrecorded hbefore)

/-- At or after the targeted retraction time, a previously live entry matching
that stable identity is no longer visible. -/
theorem retractIdentifiedBitemporalStep_not_visible_at_or_after
    (source : A.State) (entry : IdentifiedBitemporalAgentStep A)
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hid : entry.stableId = targetId)
    (hunretracted : entry.record.retractedAt = none)
    (hafter : retractionTime ≤ knowledgeTime) :
    ¬ visibleAt
      (bitemporalAgentStepRelation A source
        (retractIdentifiedBitemporalStep A entry targetId retractionTime).record)
      worldTime knowledgeTime := by
  simpa [retractIdentifiedBitemporalStep, hid, hunretracted,
    retractBitemporalAgentStep] using
    (retractedBitemporalAgentStep_not_visible_at_or_after A source entry.record
      retractionTime worldTime knowledgeTime hunretracted hafter)

/-- Retracting a target stable identity leaves query visibility of every
non-matching identity completely unchanged. -/
theorem retractIdentifiedBitemporalStep_visible_iff_of_ne
    (source : A.State) (entry : IdentifiedBitemporalAgentStep A)
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hid : entry.stableId ≠ targetId) :
    visibleAt
        (bitemporalAgentStepRelation A source
          (retractIdentifiedBitemporalStep A entry targetId retractionTime).record)
        worldTime knowledgeTime ↔
      visibleAt (bitemporalAgentStepRelation A source entry.record)
        worldTime knowledgeTime := by
  simp [retractIdentifiedBitemporalStep, hid]

/-- Unconditional pre-retraction visibility preservation for any identified
entry: whether the ID matches or not, and whether the entry was already
retracted or live, visibility at a knowledge time strictly before `retractionTime`
is preserved. -/
theorem retractIdentifiedBitemporalStep_visibleAt_before
    (source : A.State) (entry : IdentifiedBitemporalAgentStep A)
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hvisible : visibleAt (bitemporalAgentStepRelation A source entry.record)
      worldTime knowledgeTime)
    (hbefore : knowledgeTime < retractionTime) :
    visibleAt
      (bitemporalAgentStepRelation A source
        (retractIdentifiedBitemporalStep A entry targetId retractionTime).record)
      worldTime knowledgeTime := by
  by_cases hid : entry.stableId = targetId
  · by_cases hlive : entry.record.retractedAt = none
    · exact retractIdentifiedBitemporalStep_visible_before A source entry targetId
        retractionTime worldTime knowledgeTime hid hlive hvisible.1 hvisible.2.1 hbefore
    · simpa [retractIdentifiedBitemporalStep, hid, hlive] using hvisible
  · simpa [retractIdentifiedBitemporalStep, hid] using hvisible

/-- A visible recorded transition remains visible at a later query whenever
the later world and knowledge times still lie before that record's respective
upper endpoints. The lower endpoints propagate by monotonicity of `≤`. -/
theorem bitemporalAgentStepRelation_visibleAt_mono
    (source : A.State) (record : BitemporalAgentStep A)
    {worldTime knowledgeTime laterWorldTime laterKnowledgeTime : ℕ}
    (hvisible : visibleAt (bitemporalAgentStepRelation A source record)
      worldTime knowledgeTime)
    (hworld : worldTime ≤ laterWorldTime)
    (hknowledge : knowledgeTime ≤ laterKnowledgeTime)
    (hvalidEnd : beforeOptionalEnd record.validUntil laterWorldTime)
    (hretractedEnd : beforeOptionalEnd record.retractedAt laterKnowledgeTime) :
    visibleAt (bitemporalAgentStepRelation A source record)
      laterWorldTime laterKnowledgeTime := by
  change (record.validFrom ≤ worldTime ∧ beforeOptionalEnd record.validUntil worldTime) ∧
    (record.recordedAt ≤ knowledgeTime ∧ beforeOptionalEnd record.retractedAt knowledgeTime)
    at hvisible
  change (record.validFrom ≤ laterWorldTime ∧ beforeOptionalEnd record.validUntil laterWorldTime) ∧
    (record.recordedAt ≤ laterKnowledgeTime ∧ beforeOptionalEnd record.retractedAt laterKnowledgeTime)
  exact ⟨⟨hvisible.1.1.trans hworld, hvalidEnd⟩,
    ⟨hvisible.2.1.trans hknowledge, hretractedEnd⟩⟩

/-- States related by execution of a finite input trace. -/
def TraceReachable (s t : A.State) : Prop :=
  ∃ xs : List A.Input, runInputs A s xs = t

/-- A trace whose every step is visible at one fixed world-time and
knowledge-time query. The tail begins at the actual next state of the
preceding agent transition. -/
def BitemporalTraceAt (A : Agent.{u}) (worldTime knowledgeTime : ℕ) :
    A.State → List (BitemporalAgentStep A) → A.State → Prop
  | state, [], target => target = state
  | source, record :: records, target =>
      visibleAt (bitemporalAgentStepRelation A source record)
        worldTime knowledgeTime ∧
      BitemporalTraceAt A worldTime knowledgeTime
        (A.step source record.input).1 records target

namespace BitemporalTraceAt
def nil {A : Agent.{u}} {worldTime knowledgeTime : ℕ} (state : A.State) :
    BitemporalTraceAt A worldTime knowledgeTime state [] state := rfl
def cons {A : Agent.{u}} {worldTime knowledgeTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (record : BitemporalAgentStep A)
    (visible : visibleAt (bitemporalAgentStepRelation A source record)
      worldTime knowledgeTime)
    (tail : BitemporalTraceAt A worldTime knowledgeTime
      (A.step source record.input).1 records target) :
    BitemporalTraceAt A worldTime knowledgeTime source (record :: records) target :=
  ⟨visible, tail⟩
end BitemporalTraceAt

/-- Every ordinary finite input trace admits a bitemporal encoding at every
query: choose unbounded records for its inputs. Consequently the current
existential bitemporal trace relation does not restrict ordinary reachability
to a fixed provenance ledger. -/
theorem bitemporalTraceAt_of_inputs (worldTime knowledgeTime : ℕ)
    (source : A.State) (inputs : List A.Input) :
    BitemporalTraceAt A worldTime knowledgeTime source
      (inputs.map (unboundedBitemporalAgentStep A)) (runInputs A source inputs) := by
  induction inputs generalizing source with
  | nil => exact BitemporalTraceAt.nil source
  | cons input inputs ih =>
      simpa [runInputs] using
        (BitemporalTraceAt.cons (unboundedBitemporalAgentStep A input)
          (unboundedBitemporalAgentStep_visibleAt A source input worldTime knowledgeTime)
          (ih ((A.step source input).1)))

/-- A finite visible trace transports to a later bitemporal query if each
record in the trace remains inside its validity and retraction intervals. -/
theorem bitemporalTraceAt_mono_of_endpoints
    {worldTime knowledgeTime laterWorldTime laterKnowledgeTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target)
    (hworld : worldTime ≤ laterWorldTime)
    (hknowledge : knowledgeTime ≤ laterKnowledgeTime)
    (hends : ∀ record ∈ records,
      beforeOptionalEnd record.validUntil laterWorldTime ∧
        beforeOptionalEnd record.retractedAt laterKnowledgeTime) :
    BitemporalTraceAt A laterWorldTime laterKnowledgeTime source records target := by
  induction records generalizing source with
  | nil =>
      rcases trace with rfl
      exact BitemporalTraceAt.nil _
  | cons record records ih =>
      rcases trace with ⟨visible, tail⟩
      apply BitemporalTraceAt.cons record
      · exact bitemporalAgentStepRelation_visibleAt_mono A source record visible
          hworld hknowledge (hends record (List.mem_cons_self ..)).1
          (hends record (List.mem_cons_self ..)).2
      · exact ih tail (fun next hnext => hends next (List.mem_cons_of_mem _ hnext))

/-- Erasing the timestamps and provenance from a visible bitemporal trace
recovers the exact execution of its recorded inputs. -/
theorem bitemporalTraceAt_runInputs {worldTime knowledgeTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target) :
    runInputs A source (records.map (fun record => record.input)) = target := by
  induction records generalizing source with
  | nil =>
      rcases trace with rfl
      rfl
  | cons record records ih =>
      rcases trace with ⟨_, tail⟩
      simp only [List.map_cons, runInputs]
      exact ih tail

/-- Visible bitemporal traces at a fixed pair of query times compose by
concatenating their recorded steps. -/
theorem bitemporalTraceAt_append {worldTime knowledgeTime : ℕ}
    {source middle target : A.State}
    {first second : List (BitemporalAgentStep A)}
    (hfirst : BitemporalTraceAt A worldTime knowledgeTime source first middle)
    (hsecond : BitemporalTraceAt A worldTime knowledgeTime middle second target) :
    BitemporalTraceAt A worldTime knowledgeTime source (first ++ second) target := by
  induction first generalizing source with
  | nil =>
      rcases hfirst with rfl
      simpa using hsecond
  | cons record first ih =>
      rcases hfirst with ⟨visible, tail⟩
      exact BitemporalTraceAt.cons record visible (ih tail)

/-- Updating every unretracted ledger record preserves any trace that was
visible before the chosen retraction time. Inputs and state transitions are
unchanged; only the knowledge-interval upper endpoint is added. -/
theorem bitemporalTraceAt_retract_preserves_before
    {worldTime knowledgeTime retractionTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target)
    (ledger : List (BitemporalAgentStep A))
    (hmem : ∀ record, record ∈ records → record ∈ ledger)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    (hbefore : knowledgeTime < retractionTime) :
    BitemporalTraceAt A worldTime knowledgeTime source
      (records.map (fun record => record.withRetractedAt (some retractionTime))) target := by
  induction records generalizing source with
  | nil =>
      rcases trace with rfl
      exact BitemporalTraceAt.nil _
  | cons record records ih =>
      rcases trace with ⟨visible, tail⟩
      have hrecordMem : record ∈ ledger := hmem record (List.mem_cons_self ..)
      let updated : BitemporalAgentStep A :=
        record.withRetractedAt (some retractionTime)
      have hupdatedVisible :
          visibleAt (bitemporalAgentStepRelation A source updated)
            worldTime knowledgeTime := by
        simpa [updated, retractBitemporalAgentStep] using
          (retractedBitemporalAgentStep_visible_before A source record
            retractionTime worldTime knowledgeTime (hunretracted record hrecordMem)
            visible.1 visible.2.1 hbefore)
      refine BitemporalTraceAt.cons updated ?_ ?_
      · exact hupdatedVisible
      · exact ih tail (fun next hnext => hmem next (List.mem_cons_of_mem record hnext))

/-- Every bitemporal trace visible at the query time determines a genuine
finite execution path in the agent trace relation. -/
theorem traceReachable_of_bitemporalTraceAt {worldTime knowledgeTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target) :
    TraceReachable A source target :=
  ⟨records.map (fun record => record.input), bitemporalTraceAt_runInputs A trace⟩

/-- Reachability witnessed by a trace all of whose provenance records are
visible at one fixed world-time and knowledge-time query. -/
def BitemporalReachable (worldTime knowledgeTime : ℕ)
    (source target : A.State) : Prop :=
  ∃ records : List (BitemporalAgentStep A),
    BitemporalTraceAt A worldTime knowledgeTime source records target

/-- At each fixed query, existential bitemporal reachability is exactly
ordinary execution reachability. One direction forgets record metadata; the
other assigns unbounded records to every input. A query-filtered topology
requires a fixed ledger of admissible records as an additional parameter. -/
theorem bitemporalReachable_iff_traceReachable (worldTime knowledgeTime : ℕ)
    (source target : A.State) :
    BitemporalReachable A worldTime knowledgeTime source target ↔
      TraceReachable A source target := by
  constructor
  · rintro ⟨records, hrecords⟩
    exact traceReachable_of_bitemporalTraceAt A hrecords
  · rintro ⟨inputs, hinputs⟩
    refine ⟨inputs.map (unboundedBitemporalAgentStep A), ?_⟩
    rw [← hinputs]
    exact bitemporalTraceAt_of_inputs A worldTime knowledgeTime source inputs

/-- Reachability through a fixed ledger of stored bitemporal records. Unlike
`BitemporalReachable`, each record in the witnessing trace must belong to the
given ledger, so query visibility can genuinely remove execution paths. -/
def BitemporalLedgerReachable (ledger : List (BitemporalAgentStep A))
    (worldTime knowledgeTime : ℕ) (source target : A.State) : Prop :=
  ∃ records : List (BitemporalAgentStep A),
    (∀ record, record ∈ records → record ∈ ledger) ∧
      BitemporalTraceAt A worldTime knowledgeTime source records target

/-- A visible trace can be transferred to another ledger whenever each of
its records has a ledger preimage with the same input and visibility implies
visibility of that preimage. -/
theorem bitemporalTraceAt_transfer_of_record_preimages
    {worldTime knowledgeTime : ℕ} {source target : A.State}
    {records oldLedger : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target)
    (hpre : ∀ record, record ∈ records →
      ∃ oldRecord, oldRecord ∈ oldLedger ∧ oldRecord.input = record.input ∧
        ∀ source, visibleAt (bitemporalAgentStepRelation A source record)
          worldTime knowledgeTime →
          visibleAt (bitemporalAgentStepRelation A source oldRecord)
            worldTime knowledgeTime) :
    ∃ oldRecords, BitemporalTraceAt A worldTime knowledgeTime source oldRecords target ∧
      ∀ record, record ∈ oldRecords → record ∈ oldLedger := by
  induction records generalizing source with
  | nil =>
      rcases trace with rfl
      exact ⟨[], BitemporalTraceAt.nil _, by simp⟩
  | cons record records ih =>
      rcases trace with ⟨visible, tail⟩
      obtain ⟨oldRecord, hold, hinput, hvisible⟩ := hpre record (by simp)
      obtain ⟨oldTail, htail, htailMem⟩ := ih tail (by
        intro next hnext
        exact hpre next (List.mem_cons_of_mem record hnext))
      refine ⟨oldRecord :: oldTail, BitemporalTraceAt.cons oldRecord
        (hvisible source visible) ?_, ?_⟩
      · simpa [hinput] using htail
      · intro next hnext
        rcases List.mem_cons.mp hnext with hhead | htail
        · simpa [hhead] using hold
        · exact htailMem next htail

/-- A trace over the record projection of a retracted identified ledger has
a trace over the original record projection with the same endpoints. The
retraction preserves each input and only removes visibility. -/
theorem bitemporalLedgerReachable_retractIdentified_transfer
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (stableId retractionTime worldTime knowledgeTime : ℕ)
    {source target : A.State}
    (hpath : BitemporalLedgerReachable A
      ((applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime)).map
        IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime source target) :
    BitemporalLedgerReachable A (ledger.map IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime source target := by
  obtain ⟨records, hmem, htrace⟩ := hpath
  obtain ⟨oldRecords, holdTrace, holdMem⟩ :=
    bitemporalTraceAt_transfer_of_record_preimages A htrace (by
      intro record hrecord
      rcases List.mem_map.mp (hmem record hrecord) with
        ⟨updatedEntry, hupdatedEntry, rfl⟩
      rcases List.mem_map.mp hupdatedEntry with ⟨oldEntry, holdEntry, hupdate⟩
      subst updatedEntry
      refine ⟨oldEntry.record,
        List.mem_map.mpr ⟨oldEntry, holdEntry, rfl⟩, ?_, ?_⟩
      · by_cases hid : oldEntry.stableId = stableId
        · by_cases hlive : oldEntry.record.retractedAt = none
          · simp [retractIdentifiedBitemporalStep, hid, hlive]
          · simp [retractIdentifiedBitemporalStep, hid, hlive]
        · simp [retractIdentifiedBitemporalStep, hid]
      · intro querySource hvisible
        exact retractIdentifiedBitemporalStep_visibleAt_implies A
          querySource oldEntry stableId retractionTime worldTime knowledgeTime hvisible)
  exact ⟨oldRecords, holdMem, holdTrace⟩

/-- The fixed-ledger reachability relation is reflexive. -/
theorem bitemporalLedgerReachable_refl (ledger : List (BitemporalAgentStep A))
    (worldTime knowledgeTime : ℕ) (state : A.State) :
    BitemporalLedgerReachable A ledger worldTime knowledgeTime state state :=
  ⟨[], by simp, BitemporalTraceAt.nil state⟩

/-- Fixed-ledger bitemporal traces compose by concatenation; membership in the
ledger is preserved across both pieces. -/
theorem bitemporalLedgerReachable_trans (ledger : List (BitemporalAgentStep A))
    (worldTime knowledgeTime : ℕ) {source middle target : A.State}
    (first : BitemporalLedgerReachable A ledger worldTime knowledgeTime source middle)
    (second : BitemporalLedgerReachable A ledger worldTime knowledgeTime middle target) :
    BitemporalLedgerReachable A ledger worldTime knowledgeTime source target := by
  obtain ⟨firstRecords, firstMem, firstTrace⟩ := first
  obtain ⟨secondRecords, secondMem, secondTrace⟩ := second
  refine ⟨firstRecords ++ secondRecords, ?_, bitemporalTraceAt_append A firstTrace secondTrace⟩
  intro record hrecord
  rcases List.mem_append.mp hrecord with hfirst | hsecond
  · exact firstMem record hfirst
  · exact secondMem record hsecond

/-- A trace cannot make a state-changing step when every record on its path
has been retracted by the queried knowledge time. The endpoint convention is
half-open, so a query at the retraction time already excludes each step. -/
theorem bitemporalTraceAt_eq_of_retracted_records
    {worldTime knowledgeTime retractionTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target)
    (hretracted : ∀ record, record ∈ records → record.retractedAt = some retractionTime)
    (hafter : retractionTime ≤ knowledgeTime) :
    source = target := by
  cases records with
  | nil =>
      exact trace.symm
  | cons record tail =>
      rcases trace with ⟨visible, _⟩
      have hrecord := hretracted record (List.mem_cons_self ..)
      exact False.elim
        (not_visible_after_recorded_retraction
          (bitemporalAgentStepRelation A source record)
          worldTime knowledgeTime retractionTime hrecord hafter visible)

/-- If every record in a fixed ledger has been retracted by the query time,
fixed-ledger reachability is exactly equality of states. -/
theorem bitemporalLedgerReachable_iff_eq_of_retracted_ledger
    (ledger : List (BitemporalAgentStep A))
    (worldTime knowledgeTime retractionTime : ℕ)
    (hretracted : ∀ record, record ∈ ledger → record.retractedAt = some retractionTime)
    (hafter : retractionTime ≤ knowledgeTime) (source target : A.State) :
    BitemporalLedgerReachable A ledger worldTime knowledgeTime source target ↔
      source = target := by
  constructor
  · intro hpath
    obtain ⟨records, hmem, htrace⟩ := hpath
    exact bitemporalTraceAt_eq_of_retracted_records A htrace
      (fun record hrecord => hretracted record (hmem record hrecord)) hafter
  · rintro rfl
    exact bitemporalLedgerReachable_refl A ledger worldTime knowledgeTime source

/-- Retracting an entirely live ledger preserves all fixed-ledger paths in
historical queries strictly before the chosen retraction time. -/
theorem bitemporalLedgerReachable_retract_preserves_before
    (ledger : List (BitemporalAgentStep A))
    (worldTime knowledgeTime retractionTime : ℕ)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    (hbefore : knowledgeTime < retractionTime) {source target : A.State}
    (hpath : BitemporalLedgerReachable A ledger worldTime knowledgeTime source target) :
    BitemporalLedgerReachable A
      (retractBitemporalLedger A ledger retractionTime hunretracted)
      worldTime knowledgeTime source target := by
  obtain ⟨records, hmem, htrace⟩ := hpath
  refine ⟨records.map (fun record => record.withRetractedAt (some retractionTime)), ?_, ?_⟩
  · intro record hrecord
    rcases List.mem_map.mp hrecord with ⟨oldRecord, hold, hrecordEq⟩
    subst record
    refine List.mem_map.mpr ⟨oldRecord, hmem oldRecord hold, ?_⟩
    simp [hunretracted oldRecord (hmem oldRecord hold)]
  · exact bitemporalTraceAt_retract_preserves_before A htrace ledger hmem
      hunretracted hbefore

/-- A ledger produced by the one-time bulk retraction operation has no
non-reflexive reachability at or after the retraction time. -/
theorem bitemporalLedgerReachable_retract_all_iff_eq
    (ledger : List (BitemporalAgentStep A)) (retractionTime worldTime knowledgeTime : ℕ)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    (hafter : retractionTime ≤ knowledgeTime) (source target : A.State) :
    BitemporalLedgerReachable A
        (retractBitemporalLedger A ledger retractionTime hunretracted)
        worldTime knowledgeTime source target ↔ source = target := by
  apply bitemporalLedgerReachable_iff_eq_of_retracted_ledger A
    (retractBitemporalLedger A ledger retractionTime hunretracted)
    worldTime knowledgeTime retractionTime
  · intro record hrecord
    exact retractBitemporalLedger_mem_retractedAt A ledger retractionTime
      hunretracted hrecord
  · exact hafter

/-- Any visible trace over an identified entry list transports across an
ID-targeted retraction whenever the query knowledge time lies strictly before
`retractionTime`. Already-retracted entries and non-matching IDs are unchanged,
so no `retractedAt = none` assumption is required. -/
theorem bitemporalTraceAt_retractIdentified_preserves_before
    {worldTime knowledgeTime targetId retractionTime : ℕ}
    {source target : A.State}
    {entries : List (IdentifiedBitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source
      (entries.map IdentifiedBitemporalAgentStep.record) target)
    (hbefore : knowledgeTime < retractionTime) :
    BitemporalTraceAt A worldTime knowledgeTime source
      ((entries.map (fun entry =>
        retractIdentifiedBitemporalStep A entry targetId retractionTime)).map
        IdentifiedBitemporalAgentStep.record)
      target := by
  induction entries generalizing source with
  | nil =>
      rcases trace with rfl
      exact BitemporalTraceAt.nil _
  | cons entry rest ih =>
      rcases trace with ⟨visible, tail⟩
      refine BitemporalTraceAt.cons
        (retractIdentifiedBitemporalStep A entry targetId retractionTime).record
        (retractIdentifiedBitemporalStep_visibleAt_before A source entry
          targetId retractionTime worldTime knowledgeTime visible hbefore)
        ?_
      simpa [retractIdentifiedBitemporalStep_input] using ih tail

/-- Strictly before the targeted retraction time, every fixed-ledger path over
`ledger.map record` transports to the post-retraction ledger unconditionally
without assuming entries are unretracted. -/
theorem bitemporalLedgerReachable_retractIdentified_preserves_before
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hbefore : knowledgeTime < retractionTime)
    {source target : A.State}
    (hpath : BitemporalLedgerReachable A
      (ledger.map IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime source target) :
    BitemporalLedgerReachable A
      ((applyBitemporalLedgerEvent A ledger (.retract targetId retractionTime)).map
        IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime source target := by
  obtain ⟨records, hmem, htrace⟩ := hpath
  obtain ⟨newRecords, hnewTrace, hnewMem⟩ :=
    bitemporalTraceAt_transfer_of_record_preimages A htrace (by
      intro record hrecord
      rcases List.mem_map.mp (hmem record hrecord) with ⟨entry, hentry, rfl⟩
      refine ⟨(retractIdentifiedBitemporalStep A entry targetId retractionTime).record,
        List.mem_map.mpr ⟨retractIdentifiedBitemporalStep A entry targetId retractionTime,
          List.mem_map.mpr ⟨entry, hentry, rfl⟩, rfl⟩,
        retractIdentifiedBitemporalStep_input A entry targetId retractionTime, ?_⟩
      intro querySource hvisible
      exact retractIdentifiedBitemporalStep_visibleAt_before A querySource entry
        targetId retractionTime worldTime knowledgeTime hvisible hbefore)
  exact ⟨newRecords, hnewMem, hnewTrace⟩

/-- Every record occurring in a query-visible trace is visible at that
query from the state at which it occurs. -/
theorem bitemporalTraceAt_member_has_visible_step
    {worldTime knowledgeTime : ℕ} {source target : A.State}
    {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target)
    {record : BitemporalAgentStep A} (hmem : record ∈ records) :
    ∃ state : A.State,
      visibleAt (bitemporalAgentStepRelation A state record)
        worldTime knowledgeTime := by
  induction records generalizing source with
  | nil => cases hmem
  | cons record' records ih =>
      rcases trace with ⟨visible, tail⟩
      rcases List.mem_cons.mp hmem with hhead | htail
      · subst record
        exact ⟨source, visible⟩
      · exact ih tail htail

/-- At or after the retraction time, the retracted image of any entry matching
`targetId` (whether previously live or already retracted by `≤ retractionTime`)
cannot appear as a step in any visible `BitemporalTraceAt`. -/
theorem bitemporalTraceAt_retractIdentified_excludes_id_at_or_after
    {worldTime knowledgeTime targetId retractionTime : ℕ}
    {source target : A.State} {records : List (BitemporalAgentStep A)}
    (trace : BitemporalTraceAt A worldTime knowledgeTime source records target)
    (entry : IdentifiedBitemporalAgentStep A)
    (hid : entry.stableId = targetId)
    (hretractable : entry.record.retractedAt = none ∨
      ∃ t₀ ≤ retractionTime, entry.record.retractedAt = some t₀)
    (hafter : retractionTime ≤ knowledgeTime) :
    (retractIdentifiedBitemporalStep A entry targetId retractionTime).record ∉ records := by
  intro hmem
  have hexists : ∃ s : A.State,
      visibleAt (bitemporalAgentStepRelation A s
        (retractIdentifiedBitemporalStep A entry targetId retractionTime).record)
        worldTime knowledgeTime :=
    bitemporalTraceAt_member_has_visible_step A trace hmem
  obtain ⟨s, hvis⟩ := hexists
  rcases hretractable with hnone | ⟨t₀, ht₀, hsome⟩
  · exact retractIdentifiedBitemporalStep_not_visible_at_or_after A s entry
      targetId retractionTime worldTime knowledgeTime hid hnone hafter hvis
  · have hne : entry.record.retractedAt ≠ none := by simp [hsome]
    have hretracted :
        (bitemporalAgentStepRelation A s
          (retractIdentifiedBitemporalStep A entry targetId retractionTime).record).retractedAt =
          some t₀ := by
      simpa [bitemporalAgentStepRelation, retractIdentifiedBitemporalStep, hid, hne] using hsome
    exact not_visible_after_recorded_retraction
      (bitemporalAgentStepRelation A s
        (retractIdentifiedBitemporalStep A entry targetId retractionTime).record)
      worldTime knowledgeTime t₀ hretracted (ht₀.trans hafter) hvis

/-- If every entry in a replayed event-stream prefix has been retracted at some
timestamp `≤ knowledgeTime`, then fixed-ledger reachability collapses to state
equality. -/
theorem bitemporalLedgerReachable_retracted_all_iff_eq_of_events
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A) (n worldTime knowledgeTime : ℕ)
    (hretracted : ∀ entry ∈ bitemporalLedgerEventPrefix A initial events n,
      ∃ retractionTime ≤ knowledgeTime, entry.record.retractedAt = some retractionTime)
    (source target : A.State) :
    BitemporalLedgerReachable A
        ((bitemporalLedgerEventPrefix A initial events n).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime source target ↔
      source = target := by
  constructor
  · intro hpath
    obtain ⟨records, hmem, htrace⟩ := hpath
    cases records with
    | nil => exact htrace.symm
    | cons r tail =>
        rcases htrace with ⟨hvis, _⟩
        have hrMem : r ∈ (bitemporalLedgerEventPrefix A initial events n).map
            IdentifiedBitemporalAgentStep.record := hmem r (List.mem_cons_self ..)
        rcases List.mem_map.mp hrMem with ⟨entry, hentry, rfl⟩
        obtain ⟨retractionTime, hle, hret⟩ := hretracted entry hentry
        exact False.elim
          (not_visible_after_recorded_retraction
            (bitemporalAgentStepRelation A source entry.record)
            worldTime knowledgeTime retractionTime hret hle hvis)
  · rintro rfl
    exact bitemporalLedgerReachable_refl A
      ((bitemporalLedgerEventPrefix A initial events n).map
        IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime source

/-- A fixed-ledger visible path still erases to a genuine execution path. -/
theorem traceReachable_of_bitemporalLedgerReachable
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ)
    {source target : A.State}
    (h : BitemporalLedgerReachable A ledger worldTime knowledgeTime source target) :
    TraceReachable A source target := by
  obtain ⟨records, _hmem, htrace⟩ := h
  exact traceReachable_of_bitemporalTraceAt A htrace

/-- A fixed-ledger path persists to a later query whenever every record in
its witnessing trace remains valid and unretracted at that query. The ledger
membership proof is unchanged; only the visibility witnesses are transported.
-/
theorem bitemporalLedgerReachable_mono_of_endpoints
    (ledger : List (BitemporalAgentStep A))
    {worldTime knowledgeTime laterWorldTime laterKnowledgeTime : ℕ}
    {source target : A.State}
    (hpath : BitemporalLedgerReachable A ledger worldTime knowledgeTime source target)
    (hworld : worldTime ≤ laterWorldTime)
    (hknowledge : knowledgeTime ≤ laterKnowledgeTime)
    (hends : ∀ record ∈ ledger,
      beforeOptionalEnd record.validUntil laterWorldTime ∧
        beforeOptionalEnd record.retractedAt laterKnowledgeTime) :
    BitemporalLedgerReachable A ledger laterWorldTime laterKnowledgeTime source target := by
  obtain ⟨records, hmem, htrace⟩ := hpath
  refine ⟨records, hmem, ?_⟩
  apply bitemporalTraceAt_mono_of_endpoints A htrace hworld hknowledge
  intro record hrecord
  exact hends record (hmem record hrecord)

/-- Alexandrov topology generated by paths in a fixed bitemporal ledger. -/
@[instance_reducible]
def bitemporalLedgerReachabilityTopology
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ) :
    TopologicalSpace A.State where
  IsOpen U := ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A ledger worldTime knowledgeTime s t → t ∈ U
  isOpen_univ := by intro s t _ _; trivial
  isOpen_inter := by
    intro U V hU hV s t hs hst
    exact ⟨hU hs.1 hst, hV hs.2 hst⟩
  isOpen_sUnion := by
    intro S hS s t hs hst
    rcases hs with ⟨U, hUS, hsU⟩
    exact ⟨U, hUS, hS U hUS hsU hst⟩

/-- Retraction of an identified record ledger induces a continuous identity
map from the retracted record-projection topology to the original one, at
every fixed bitemporal query. The proof transfers each visible retracted-ledger
path back to its original ledger records. -/
theorem continuous_id_of_retractIdentifiedBitemporalLedger
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (stableId retractionTime worldTime knowledgeTime : ℕ) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        ((applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime)).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        (ledger.map IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      id := by
  rw [continuous_id_iff_le]
  intro U hopen
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A
      ((applyBitemporalLedgerEvent A ledger (.retract stableId retractionTime)).map
        IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime s t → t ∈ U
  intro s t hs hpath
  exact hopen hs (bitemporalLedgerReachable_retractIdentified_transfer A
    ledger stableId retractionTime worldTime knowledgeTime hpath)

/-- Strictly before the targeted retraction time, the identity map is also
continuous from the original record-projection topology to the retracted one,
because no live path is lost prior to retraction. -/
theorem continuous_id_of_retractIdentifiedBitemporalLedger_before
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hbefore : knowledgeTime < retractionTime) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        (ledger.map IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        ((applyBitemporalLedgerEvent A ledger (.retract targetId retractionTime)).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      id := by
  rw [continuous_id_iff_le]
  intro U hopen
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A
      (ledger.map IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime s t → t ∈ U
  intro s t hs hpath
  exact hopen hs (bitemporalLedgerReachable_retractIdentified_preserves_before A
    ledger targetId retractionTime worldTime knowledgeTime hbefore hpath)

/-- Strictly before the targeted retraction time, the reachability topology
of the retracted identified ledger equals the original reachability topology. -/
theorem bitemporalLedgerReachabilityTopology_retractIdentified_eq_before
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (targetId retractionTime worldTime knowledgeTime : ℕ)
    (hbefore : knowledgeTime < retractionTime) :
    bitemporalLedgerReachabilityTopology A
        ((applyBitemporalLedgerEvent A ledger (.retract targetId retractionTime)).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime =
      bitemporalLedgerReachabilityTopology A
        (ledger.map IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime := by
  apply le_antisymm
  · exact continuous_id_iff_le.mp
      (continuous_id_of_retractIdentifiedBitemporalLedger A
        ledger targetId retractionTime worldTime knowledgeTime)
  · exact continuous_id_iff_le.mp
      (continuous_id_of_retractIdentifiedBitemporalLedger_before A
        ledger targetId retractionTime worldTime knowledgeTime hbefore)

/-- Enlarging the available ledger preserves every path witnessed by the old
ledger. The timestamps and visibility proof are unchanged; only ledger
membership is transported along the list inclusion. -/
theorem bitemporalLedgerReachable_mono_of_ledger_subset
    {ledger largerLedger : List (BitemporalAgentStep A)}
    (hledger : ∀ record, record ∈ ledger → record ∈ largerLedger)
    (worldTime knowledgeTime : ℕ) {source target : A.State}
    (hpath : BitemporalLedgerReachable A ledger worldTime knowledgeTime
      source target) :
    BitemporalLedgerReachable A largerLedger worldTime knowledgeTime
      source target := by
  obtain ⟨records, hmem, htrace⟩ := hpath
  exact ⟨records, fun record hrecord => hledger record (hmem record hrecord), htrace⟩

/-- Under ledger inclusion, every open set for the larger ledger is open for
the smaller ledger. Adding available records adds reachability arrows and
therefore can only coarsen this forward-reachability topology. -/
theorem bitemporalLedgerOpen_mono_of_ledger_subset
    {ledger largerLedger : List (BitemporalAgentStep A)}
    (hledger : ∀ record, record ∈ ledger → record ∈ largerLedger)
    (worldTime knowledgeTime : ℕ) (U : Set A.State)
    (hopen : @IsOpen A.State
      (bitemporalLedgerReachabilityTopology A largerLedger worldTime knowledgeTime) U) :
    @IsOpen A.State
      (bitemporalLedgerReachabilityTopology A ledger worldTime knowledgeTime) U := by
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A ledger worldTime knowledgeTime s t → t ∈ U
  intro s t hs hpath
  exact hopen hs (bitemporalLedgerReachable_mono_of_ledger_subset A hledger
    worldTime knowledgeTime hpath)

/-- The identity on agent states is continuous from the topology of a smaller
ledger to that of a ledger extension. This is the topological inclusion law
for append-only growth at a fixed temporal query. -/
theorem continuous_id_of_ledger_subset
    {ledger largerLedger : List (BitemporalAgentStep A)}
    (hledger : ∀ record, record ∈ ledger → record ∈ largerLedger)
    (worldTime knowledgeTime : ℕ) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A ledger worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A largerLedger worldTime knowledgeTime)
      id := by
  rw [continuous_id_iff_le]
  intro U hopen
  exact bitemporalLedgerOpen_mono_of_ledger_subset A hledger
    worldTime knowledgeTime U hopen

/-- Each identified-ledger replay step induces a continuous identity map in
the direction dictated by the event: append maps from the old topology to
the enlarged one, while retraction maps from the updated topology back to the
prior one. This is the one-step zigzag law for the event stream. -/
theorem continuous_id_of_bitemporalLedgerEvent
    (ledger : List (IdentifiedBitemporalAgentStep A))
    (event : BitemporalLedgerEvent A) (worldTime knowledgeTime : ℕ) :
    match event with
    | .append entry =>
        @Continuous A.State A.State
          (bitemporalLedgerReachabilityTopology A
            (ledger.map IdentifiedBitemporalAgentStep.record)
            worldTime knowledgeTime)
          (bitemporalLedgerReachabilityTopology A
            ((applyBitemporalLedgerEvent A ledger (.append entry)).map
              IdentifiedBitemporalAgentStep.record)
            worldTime knowledgeTime)
          id
    | .retract stableId retractionTime =>
        @Continuous A.State A.State
          (bitemporalLedgerReachabilityTopology A
            ((applyBitemporalLedgerEvent A ledger
              (.retract stableId retractionTime)).map
                IdentifiedBitemporalAgentStep.record)
            worldTime knowledgeTime)
          (bitemporalLedgerReachabilityTopology A
            (ledger.map IdentifiedBitemporalAgentStep.record)
            worldTime knowledgeTime)
          id := by
  cases event with
  | append entry =>
      apply continuous_id_of_ledger_subset A
      intro record hrecord
      simp only [List.mem_map] at hrecord ⊢
      rcases hrecord with ⟨identified, hidentified, rfl⟩
      exact ⟨identified, List.mem_append_left _ hidentified, rfl⟩
  | retract stableId retractionTime =>
      exact continuous_id_of_retractIdentifiedBitemporalLedger A
        ledger stableId retractionTime worldTime knowledgeTime

/-- A vertex of the event-indexed topology diagram. The event stream is part
of the vertex type so the corresponding quiver instance cannot be confused
with an unrelated graph on natural-number indices. -/
@[ext] structure BitemporalLedgerEventVertex
    (_events : ℕ → BitemporalLedgerEvent A) : Type where
  idx : ℕ
  deriving Inhabited

/-- Edges remember the actual event equation and point in its induced
continuity direction: append goes forward, while retraction goes backward. -/
def BitemporalLedgerEventEdge
    (events : ℕ → BitemporalLedgerEvent A)
    (x y : BitemporalLedgerEventVertex A events) : Type u :=
  Sum
    { entry : IdentifiedBitemporalAgentStep A //
        y = ⟨x.idx + 1⟩ ∧ events x.idx = .append entry }
    { p : ℕ × ℕ //
        x = ⟨y.idx + 1⟩ ∧ events y.idx = .retract p.1 p.2 }

instance bitemporalLedgerEventVertexQuiver
    (events : ℕ → BitemporalLedgerEvent A) :
    Quiver (BitemporalLedgerEventVertex A events) where
  Hom := BitemporalLedgerEventEdge (events := events)

/-- The topology assigned to an event-stream vertex is the fixed-query
reachability topology of the ledger obtained by replaying that prefix. -/
def bitemporalLedgerEventTopologyAt
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ)
    (v : BitemporalLedgerEventVertex A events) : TopCat.{u} :=
  @TopCat.of A.State (bitemporalLedgerReachabilityTopology A
    ((bitemporalLedgerEventPrefix A initial events v.idx).map
      IdentifiedBitemporalAgentStep.record)
    worldTime knowledgeTime)

/-- The event quiver acts on the topology diagram by the continuous identity
maps proved for each append or retraction event. -/
def bitemporalLedgerEventTopologyQuiverMap
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ) :
    BitemporalLedgerEventVertex A events ⥤q TopCat.{u} where
  obj := bitemporalLedgerEventTopologyAt A initial events worldTime knowledgeTime
  map {x y} (edge : BitemporalLedgerEventEdge (A := A) (events := events) x y) := by
    cases edge with
    | inl h =>
        rcases h with ⟨entry, rfl, hevent⟩
        have hcont : @Continuous A.State A.State
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events x.idx).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (bitemporalLedgerReachabilityTopology A
              ((applyBitemporalLedgerEvent A
                (bitemporalLedgerEventPrefix A initial events x.idx) (.append entry)).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime) id := by
          exact continuous_id_of_bitemporalLedgerEvent A
            (bitemporalLedgerEventPrefix A initial events x.idx) (.append entry)
            worldTime knowledgeTime
        have hcontNext : @Continuous A.State A.State
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events x.idx).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events (x.idx + 1)).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime) id := by
          rw [bitemporalLedgerEventPrefix_succ, hevent]
          exact hcont
        simpa [bitemporalLedgerEventTopologyAt,
          bitemporalLedgerEventPrefix_succ, hevent] using
          (@TopCat.ofHom A.State A.State
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events x.idx).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events (x.idx + 1)).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (@ContinuousMap.mk A.State A.State
              (bitemporalLedgerReachabilityTopology A
                ((bitemporalLedgerEventPrefix A initial events x.idx).map
                  IdentifiedBitemporalAgentStep.record)
                worldTime knowledgeTime)
              (bitemporalLedgerReachabilityTopology A
                ((bitemporalLedgerEventPrefix A initial events (x.idx + 1)).map
                  IdentifiedBitemporalAgentStep.record)
                worldTime knowledgeTime)
              id hcontNext))
    | inr h =>
        rcases h with ⟨⟨stableId, retractionTime⟩, rfl, hevent⟩
        have hcont : @Continuous A.State A.State
            (bitemporalLedgerReachabilityTopology A
              ((applyBitemporalLedgerEvent A
                (bitemporalLedgerEventPrefix A initial events y.idx)
                (.retract stableId retractionTime)).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events y.idx).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime) id := by
          exact continuous_id_of_bitemporalLedgerEvent A
            (bitemporalLedgerEventPrefix A initial events y.idx)
            (.retract stableId retractionTime) worldTime knowledgeTime
        have hcontNext : @Continuous A.State A.State
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events (y.idx + 1)).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events y.idx).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime) id := by
          rw [bitemporalLedgerEventPrefix_succ, hevent]
          exact hcont
        simpa [bitemporalLedgerEventTopologyAt,
          bitemporalLedgerEventPrefix_succ, hevent] using
          (@TopCat.ofHom A.State A.State
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events (y.idx + 1)).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (bitemporalLedgerReachabilityTopology A
              ((bitemporalLedgerEventPrefix A initial events y.idx).map
                IdentifiedBitemporalAgentStep.record)
              worldTime knowledgeTime)
            (@ContinuousMap.mk A.State A.State
              (bitemporalLedgerReachabilityTopology A
                ((bitemporalLedgerEventPrefix A initial events (y.idx + 1)).map
                  IdentifiedBitemporalAgentStep.record)
                worldTime knowledgeTime)
              (bitemporalLedgerReachabilityTopology A
                ((bitemporalLedgerEventPrefix A initial events y.idx).map
                  IdentifiedBitemporalAgentStep.record)
                worldTime knowledgeTime)
              id hcontNext))

/-- Arbitrary finite paths in the event quiver compose to continuous maps in
`TopCat`; this is the categorical zigzag diagram generated by the event
stream. -/
def bitemporalLedgerEventTopologyDiagram
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ) :
    CategoryTheory.Paths (BitemporalLedgerEventVertex A events) ⥤ TopCat.{u} :=
  CategoryTheory.Paths.lift
    (bitemporalLedgerEventTopologyQuiverMap A initial events
      worldTime knowledgeTime)

/-- Degree-`k` singular homology of the mixed-direction event topology
diagram. Since this is a functor on the path category, append and retract
maps compose in their actual zigzag directions. -/
noncomputable def bitemporalLedgerEventHomologyDiagram
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime k : ℕ) :
    CategoryTheory.Paths (BitemporalLedgerEventVertex A events) ⥤
      AddCommGrpCat.{u} :=
  bitemporalLedgerEventTopologyDiagram A initial events worldTime knowledgeTime ⋙
    (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
      AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The finite ledger visible after `n` append events in an ordered stream of
bitemporal records. The prefix convention starts with the empty ledger and
adds exactly `events n` when advancing from `n` to `n + 1`. -/
def bitemporalLedgerStreamPrefix (events : ℕ → BitemporalAgentStep A) :
    ℕ → List (BitemporalAgentStep A)
  | 0 => []
  | n + 1 => bitemporalLedgerStreamPrefix events n ++ [events n]

/-- Consecutive stream prefixes are related by actual list append. -/
theorem bitemporalLedgerStreamPrefix_succ (events : ℕ → BitemporalAgentStep A)
    (n : ℕ) :
    bitemporalLedgerStreamPrefix A events (n + 1) =
      bitemporalLedgerStreamPrefix A events n ++ [events n] := rfl

/-- Every record available in an earlier finite stream prefix is still in a
later prefix. -/
theorem bitemporalLedgerStreamPrefix_mono (events : ℕ → BitemporalAgentStep A)
    {m n : ℕ} (hmn : m ≤ n) {record : BitemporalAgentStep A}
    (hrecord : record ∈ bitemporalLedgerStreamPrefix A events m) :
    record ∈ bitemporalLedgerStreamPrefix A events n := by
  induction n generalizing m with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero (by simpa using hmn)
      subst m
      exact hrecord
  | succ n ih =>
      by_cases hm : m ≤ n
      · have hmem := ih hm hrecord
        change record ∈ bitemporalLedgerStreamPrefix A events n ++ [events n]
        exact List.mem_append.mpr (Or.inl hmem)
      · have hnm : n < m := Nat.lt_of_not_ge hm
        have hle : n + 1 ≤ m := Nat.succ_le_of_lt hnm
        have hmEq : m = n + 1 := Nat.le_antisymm hmn hle
        subst m
        exact hrecord

/-- Fixed-query bitemporal reachability is monotone along a record stream's
finite prefixes. This is genuine append-only persistence of each witnessed
path, with its interval-visibility evidence retained. -/
theorem bitemporalLedgerStreamReachable_mono (events : ℕ → BitemporalAgentStep A)
    (worldTime knowledgeTime : ℕ) {m n : ℕ} (hmn : m ≤ n)
    {source target : A.State}
    (hpath : BitemporalLedgerReachable A
      (bitemporalLedgerStreamPrefix A events m) worldTime knowledgeTime source target) :
    BitemporalLedgerReachable A
      (bitemporalLedgerStreamPrefix A events n) worldTime knowledgeTime source target :=
  bitemporalLedgerReachable_mono_of_ledger_subset A
    (fun record hrecord => bitemporalLedgerStreamPrefix_mono A events hmn hrecord)
    worldTime knowledgeTime hpath

/-- The identity on agent states continuously maps each ledger-prefix
topology to every later prefix topology at the same temporal query. -/
theorem continuous_id_of_bitemporalLedgerStreamPrefix_mono
    (events : ℕ → BitemporalAgentStep A) (worldTime knowledgeTime : ℕ)
    {m n : ℕ} (hmn : m ≤ n) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        (bitemporalLedgerStreamPrefix A events m) worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        (bitemporalLedgerStreamPrefix A events n) worldTime knowledgeTime)
      id :=
  continuous_id_of_ledger_subset A
    (fun record hrecord => bitemporalLedgerStreamPrefix_mono A events hmn hrecord)
    worldTime knowledgeTime

/-- The topological persistence diagram of finite prefixes of an append-only
bitemporal record stream, at a fixed world-time and knowledge-time query.
Its objects are the state space with each prefix's reachability topology and
its bonding maps are the continuous identity maps proved above. -/
def bitemporalLedgerStreamTopologyDiagram
    (events : ℕ → BitemporalAgentStep A) (worldTime knowledgeTime : ℕ) :
    ℕ ⥤ TopCat.{u} := by
  let X : ℕ → TopCat.{u} := fun n =>
    @TopCat.of A.State (bitemporalLedgerReachabilityTopology A
      (bitemporalLedgerStreamPrefix A events n) worldTime knowledgeTime)
  refine Functor.ofSequence (X := X) fun n => ?_
  let sourceTopology : TopologicalSpace A.State := (X n).str
  let targetTopology : TopologicalSpace A.State := (X (n + 1)).str
  let stepMap : @ContinuousMap A.State A.State sourceTopology targetTopology :=
    @ContinuousMap.mk A.State A.State sourceTopology targetTopology id
      (continuous_id_of_bitemporalLedgerStreamPrefix_mono A events
        worldTime knowledgeTime (Nat.le_succ n))
  exact @TopCat.ofHom A.State A.State sourceTopology targetTopology stepMap

/-- The degree-`k` singular homology persistence module of the topology
induced by finite prefixes of an append-only bitemporal record stream. Its
maps are induced by the continuous identity maps between prefix topologies. -/
noncomputable def bitemporalLedgerStreamHomologyDiagram
    (events : ℕ → BitemporalAgentStep A) (worldTime knowledgeTime k : ℕ) :
    ℕ ⥤ AddCommGrpCat.{u} :=
  bitemporalLedgerStreamTopologyDiagram A events worldTime knowledgeTime ⋙
  (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

@[simp] theorem bitemporalLedgerStreamHomologyDiagram_obj
    (events : ℕ → BitemporalAgentStep A) (worldTime knowledgeTime k n : ℕ) :
    (bitemporalLedgerStreamHomologyDiagram A events worldTime knowledgeTime k).obj n =
      ((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj
        ((bitemporalLedgerStreamTopologyDiagram A events worldTime knowledgeTime).obj n) := rfl

@[simp] theorem bitemporalLedgerStreamHomologyDiagram_map
    (events : ℕ → BitemporalAgentStep A) (worldTime knowledgeTime k : ℕ)
    {m n : ℕ} (f : m ⟶ n) :
    (bitemporalLedgerStreamHomologyDiagram A events worldTime knowledgeTime k).map f =
      ((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map
        ((bitemporalLedgerStreamTopologyDiagram A events worldTime knowledgeTime).map f) := rfl

/-- After all ledger entries are retracted, the induced reachability
topology is discrete at that query: every subset is open. -/
theorem bitemporalLedgerReachability_after_retract_all_isOpen
    (ledger : List (BitemporalAgentStep A)) (retractionTime worldTime knowledgeTime : ℕ)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    (hafter : retractionTime ≤ knowledgeTime) (U : Set A.State) :
    @IsOpen A.State
      (bitemporalLedgerReachabilityTopology A
        (retractBitemporalLedger A ledger retractionTime hunretracted)
        worldTime knowledgeTime) U := by
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A
      (retractBitemporalLedger A ledger retractionTime hunretracted)
      worldTime knowledgeTime s t → t ∈ U
  intro s t hs hreach
  have hst := (bitemporalLedgerReachable_retract_all_iff_eq A ledger
    retractionTime worldTime knowledgeTime hunretracted hafter s t).1 hreach
  simpa [hst] using hs

/-- Before the recorded retraction time, bulk retraction induces a continuous
identity map from the original ledger topology to the retracted-ledger
topology, because every old path is retained at that query. -/
theorem continuous_id_of_retract_all_before
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime retractionTime : ℕ)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    (hbefore : knowledgeTime < retractionTime) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A ledger worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        (retractBitemporalLedger A ledger retractionTime hunretracted)
        worldTime knowledgeTime)
      id := by
  rw [continuous_id_iff_le]
  intro U hopen
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A ledger worldTime knowledgeTime s t → t ∈ U
  intro s t hs hreach
  exact hopen hs (bitemporalLedgerReachable_retract_preserves_before A
    ledger worldTime knowledgeTime retractionTime hunretracted hbefore hreach)

/-- At or after a bulk retraction time, the retracted-ledger topology maps
continuously by identity to the original topology: the former has only
equality paths, which are present in every reachability relation. -/
theorem continuous_id_of_retract_all_after
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime retractionTime : ℕ)
    (hunretracted : ∀ record, record ∈ ledger → record.retractedAt = none)
    (hafter : retractionTime ≤ knowledgeTime) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        (retractBitemporalLedger A ledger retractionTime hunretracted)
        worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A ledger worldTime knowledgeTime)
      id := by
  rw [continuous_id_iff_le]
  intro U hopen
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A
      (retractBitemporalLedger A ledger retractionTime hunretracted)
      worldTime knowledgeTime s t → t ∈ U
  intro s t hs hreach
  have hEq := (bitemporalLedgerReachable_retract_all_iff_eq A ledger
    retractionTime worldTime knowledgeTime hunretracted hafter s t).1 hreach
  subst t
  exact hopen hs (bitemporalLedgerReachable_refl A ledger worldTime knowledgeTime s)

/-- If every entry in a replayed event-stream prefix has been retracted at some
timestamp `≤ knowledgeTime`, then the induced reachability topology is discrete:
every subset of `A.State` is open. -/
theorem bitemporalLedgerReachability_collapse_discrete_of_events
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A) (n worldTime knowledgeTime : ℕ)
    (hretracted : ∀ entry ∈ bitemporalLedgerEventPrefix A initial events n,
      ∃ retractionTime ≤ knowledgeTime, entry.record.retractedAt = some retractionTime)
    (U : Set A.State) :
    @IsOpen A.State
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events n).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      U := by
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalLedgerReachable A
      ((bitemporalLedgerEventPrefix A initial events n).map
        IdentifiedBitemporalAgentStep.record)
      worldTime knowledgeTime s t → t ∈ U
  intro s t hs hreach
  have hst := (bitemporalLedgerReachable_retracted_all_iff_eq_of_events A
    initial events n worldTime knowledgeTime hretracted s t).1 hreach
  simpa [hst] using hs

/-- Vertex wrapper for the mixed-direction event-stream zigzag category,
indexing replay prefixes of `events : ℕ → BitemporalLedgerEvent A`. -/
def BitemporalEventStep (A : Agent.{u})
    (_events : ℕ → BitemporalLedgerEvent A) : Type := ℕ

/-- Quiver on `BitemporalEventStep A events`: an append at step `n` gives an
arrow `n ⟶ n + 1`, while a retraction at step `n` gives an arrow `n + 1 ⟶ n`. -/
instance bitemporalEventStepQuiver
    (events : ℕ → BitemporalLedgerEvent A) :
    Quiver (BitemporalEventStep A events) where
  Hom x y :=
    let n : ℕ := x
    let m : ℕ := y
    PLift (
      (m = n + 1 ∧ ∃ entry, events n = .append entry) ∨
      (n = m + 1 ∧ ∃ targetId retractionTime, events m = .retract targetId retractionTime))

/-- Construct an append arrow `n ⟶ n + 1` in `BitemporalEventStep A events`. -/
def bitemporalEventStepAppendHom
    (events : ℕ → BitemporalLedgerEvent A) (n : ℕ)
    (entry : IdentifiedBitemporalAgentStep A)
    (hevent : events n = .append entry) :
    (show BitemporalEventStep A events from n) ⟶
      (show BitemporalEventStep A events from n + 1) :=
  ⟨Or.inl ⟨rfl, entry, hevent⟩⟩

/-- Construct a retraction arrow `n + 1 ⟶ n` in `BitemporalEventStep A events`. -/
def bitemporalEventStepRetractHom
    (events : ℕ → BitemporalLedgerEvent A) (n targetId retractionTime : ℕ)
    (hevent : events n = .retract targetId retractionTime) :
    (show BitemporalEventStep A events from n + 1) ⟶
      (show BitemporalEventStep A events from n) :=
  ⟨Or.inr ⟨rfl, targetId, retractionTime, hevent⟩⟩

/-- The `TopCat.{u}` object assigned to step `n` of a bitemporal event stream:
`A.State` equipped with the fixed-query reachability topology of the replayed
prefix `bitemporalLedgerEventPrefix A initial events n`. -/
def bitemporalEventTopologyObj
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ)
    (n : BitemporalEventStep A events) : TopCat.{u} :=
  @TopCat.of A.State (bitemporalLedgerReachabilityTopology A
    ((bitemporalLedgerEventPrefix A initial events n).map
      IdentifiedBitemporalAgentStep.record)
    worldTime knowledgeTime)

/-- Continuity of the identity map along any arrow of the mixed-direction
event-step quiver. -/
theorem bitemporalEventStep_hom_continuous
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ)
    {x y : BitemporalEventStep A events}
    (e : x ⟶ y) :
    @Continuous A.State A.State
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime x).str
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime y).str
      id := by
  let nx : ℕ := x
  let ny : ℕ := y
  rcases e with ⟨⟨hm, entry, hevent⟩ | ⟨hn, targetId, retractionTime, hevent⟩⟩
  · have hm' : ny = nx + 1 := hm
    change @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events nx).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events ny).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      id
    rw [hm', bitemporalLedgerEventPrefix_succ, hevent]
    exact continuous_id_of_bitemporalLedgerEvent A
      (bitemporalLedgerEventPrefix A initial events nx) (.append entry)
      worldTime knowledgeTime
  · have hn' : nx = ny + 1 := hn
    change @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events nx).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events ny).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      id
    rw [hn', bitemporalLedgerEventPrefix_succ, hevent]
    exact continuous_id_of_bitemporalLedgerEvent A
      (bitemporalLedgerEventPrefix A initial events ny)
      (.retract targetId retractionTime) worldTime knowledgeTime

/-- The prefunctor from the mixed-direction event-step quiver into `TopCat.{u}`,
sending each step to `bitemporalEventTopologyObj` and each append/retract arrow
to the continuous identity map. -/
def bitemporalEventZigzagTopologyQuiverMap
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ) :
    BitemporalEventStep A events ⥤q TopCat.{u} where
  obj := bitemporalEventTopologyObj A initial events worldTime knowledgeTime
  map {x y} e :=
    @TopCat.ofHom A.State A.State
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime x).str
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime y).str
      (@ContinuousMap.mk A.State A.State
        (bitemporalEventTopologyObj A initial events worldTime knowledgeTime x).str
        (bitemporalEventTopologyObj A initial events worldTime knowledgeTime y).str
        id (bitemporalEventStep_hom_continuous A initial events worldTime knowledgeTime e))

/-- Mixed-direction event-stream zigzag functor from the path category
`CategoryTheory.Paths (BitemporalEventStep A events)` into `TopCat.{u}`. -/
def bitemporalEventZigzagTopologyDiagram
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ) :
    CategoryTheory.Paths (BitemporalEventStep A events) ⥤ TopCat.{u} :=
  CategoryTheory.Paths.lift
    (bitemporalEventZigzagTopologyQuiverMap A initial events worldTime knowledgeTime)

/-- Mixed-direction event-stream zigzag homology diagram in degree `k`, obtained
by postcomposing `bitemporalEventZigzagTopologyDiagram` with Mathlib's singular
homology functor. -/
noncomputable def bitemporalEventZigzagHomologyDiagram
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime k : ℕ) :
    CategoryTheory.Paths (BitemporalEventStep A events) ⥤ AddCommGrpCat.{u} :=
  bitemporalEventZigzagTopologyDiagram A initial events worldTime knowledgeTime ⋙
  (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))

@[simp] theorem bitemporalEventZigzagTopologyDiagram_obj
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime : ℕ) (n : BitemporalEventStep A events) :
    (bitemporalEventZigzagTopologyDiagram A initial events worldTime knowledgeTime).obj n =
      bitemporalEventTopologyObj A initial events worldTime knowledgeTime n := rfl

@[simp] theorem bitemporalEventZigzagHomologyDiagram_obj
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime k : ℕ) (n : BitemporalEventStep A events) :
    (bitemporalEventZigzagHomologyDiagram A initial events worldTime knowledgeTime k).obj n =
      ((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj
        (bitemporalEventTopologyObj A initial events worldTime knowledgeTime n) := rfl

/-- Unconditionally (without requiring live-only entries), any retraction arrow
at step `n` with `events n = .retract targetId retractionTime` induces an
isomorphism in `TopCat.{u}` whenever `knowledgeTime < retractionTime`. -/
theorem bitemporalEventZigzag_retract_isIso_before
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime n targetId retractionTime : ℕ)
    (hevent : events n = .retract targetId retractionTime)
    (hbefore : knowledgeTime < retractionTime)
    (e : (show BitemporalEventStep A events from n + 1) ⟶
      (show BitemporalEventStep A events from n)) :
    IsIso
      ((bitemporalEventZigzagTopologyDiagram A initial events worldTime knowledgeTime).map
        ((CategoryTheory.Paths.of (BitemporalEventStep A events)).map e)) := by
  let x : BitemporalEventStep A events := n + 1
  let y : BitemporalEventStep A events := n
  have hcontInv : @Continuous A.State A.State
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime y).str
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime x).str
      id := by
    have hcont := continuous_id_of_retractIdentifiedBitemporalLedger_before A
      (bitemporalLedgerEventPrefix A initial events n)
      targetId retractionTime worldTime knowledgeTime hbefore
    change @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events n).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      (bitemporalLedgerReachabilityTopology A
        ((bitemporalLedgerEventPrefix A initial events (n + 1)).map
          IdentifiedBitemporalAgentStep.record)
        worldTime knowledgeTime)
      id
    rw [bitemporalLedgerEventPrefix_succ, hevent]
    exact hcont
  let invHom :
      bitemporalEventTopologyObj A initial events worldTime knowledgeTime y ⟶
        bitemporalEventTopologyObj A initial events worldTime knowledgeTime x :=
    @TopCat.ofHom A.State A.State
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime y).str
      (bitemporalEventTopologyObj A initial events worldTime knowledgeTime x).str
      (@ContinuousMap.mk A.State A.State
        (bitemporalEventTopologyObj A initial events worldTime knowledgeTime y).str
        (bitemporalEventTopologyObj A initial events worldTime knowledgeTime x).str
        id hcontInv)
  refine ⟨⟨invHom, ?_, ?_⟩⟩
  · ext s
    rfl
  · ext s
    rfl

/-- Consequently, every pre-retraction arrow induces an isomorphism on singular
homology in every degree `k`. -/
theorem bitemporalEventZigzag_retract_homology_isIso_before
    (initial : List (IdentifiedBitemporalAgentStep A))
    (events : ℕ → BitemporalLedgerEvent A)
    (worldTime knowledgeTime k n targetId retractionTime : ℕ)
    (hevent : events n = .retract targetId retractionTime)
    (hbefore : knowledgeTime < retractionTime)
    (e : (show BitemporalEventStep A events from n + 1) ⟶
      (show BitemporalEventStep A events from n)) :
    IsIso
      ((bitemporalEventZigzagHomologyDiagram A initial events worldTime knowledgeTime k).map
        ((CategoryTheory.Paths.of (BitemporalEventStep A events)).map e)) := by
  have : IsIso
      ((bitemporalEventZigzagTopologyDiagram A initial events worldTime knowledgeTime).map
        ((CategoryTheory.Paths.of (BitemporalEventStep A events)).map e)) :=
    bitemporalEventZigzag_retract_isIso_before A initial events worldTime
      knowledgeTime n targetId retractionTime hevent hbefore e
  change IsIso
    (((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))).map
      ((bitemporalEventZigzagTopologyDiagram A initial events worldTime knowledgeTime).map
        ((CategoryTheory.Paths.of (BitemporalEventStep A events)).map e)))
  infer_instance

theorem bitemporalReachable_refl (worldTime knowledgeTime : ℕ)
    (state : A.State) :
    BitemporalReachable A worldTime knowledgeTime state state :=
  ⟨[], BitemporalTraceAt.nil state⟩

theorem bitemporalReachable_trans (worldTime knowledgeTime : ℕ)
    {source middle target : A.State}
    (h₁ : BitemporalReachable A worldTime knowledgeTime source middle)
    (h₂ : BitemporalReachable A worldTime knowledgeTime middle target) :
    BitemporalReachable A worldTime knowledgeTime source target := by
  obtain ⟨first, hfirst⟩ := h₁
  obtain ⟨second, hsecond⟩ := h₂
  exact ⟨first ++ second, bitemporalTraceAt_append A hfirst hsecond⟩

/-- A visible provenance trace is an ordinary execution trace after its
timestamps and provenance witnesses are forgotten. -/
theorem traceReachable_of_bitemporalReachable
    (worldTime knowledgeTime : ℕ) {source target : A.State}
    (h : BitemporalReachable A worldTime knowledgeTime source target) :
    TraceReachable A source target := by
  obtain ⟨records, hrecords⟩ := h
  exact traceReachable_of_bitemporalTraceAt A hrecords

/-- The Alexandrov topology generated by existential query-visible
bitemporal execution. With the current unconstrained record carrier this is
the ordinary execution-reachability topology; a fixed-ledger restriction is
not part of this definition. -/
@[instance_reducible]
def bitemporalReachabilityTopology (worldTime knowledgeTime : ℕ) :
    TopologicalSpace A.State where
  IsOpen U := ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalReachable A worldTime knowledgeTime s t → t ∈ U
  isOpen_univ := by
    intro s t _ _
    trivial
  isOpen_inter := by
    intro U V hU hV s t hs hst
    exact ⟨hU hs.1 hst, hV hs.2 hst⟩
  isOpen_sUnion := by
    intro S hS s t hs hst
    rcases hs with ⟨U, hUS, hsU⟩
    exact ⟨U, hUS, hS U hUS hsU hst⟩

/-- A state tagged with the world-time and knowledge-time at which its
bitemporal execution arrows are evaluated. -/
def BitemporalState (A : Agent.{u}) (_worldTime _knowledgeTime : ℕ) : Type u :=
  A.State

/-- At a fixed temporal query, visible bitemporal traces form a category:
objects are query-tagged agent states and arrows retain the recorded steps. -/
instance bitemporalStateCategory (worldTime knowledgeTime : ℕ) :
    Category (BitemporalState A worldTime knowledgeTime) where
  Hom source target :=
    {records : List (BitemporalAgentStep A) //
      BitemporalTraceAt A worldTime knowledgeTime source records target}
  id state := ⟨[], BitemporalTraceAt.nil state⟩
  comp first second :=
    ⟨first.1 ++ second.1,
      bitemporalTraceAt_append A first.2 second.2⟩
  id_comp arrow := by
    apply Subtype.ext
    exact List.nil_append arrow.1
  comp_id arrow := by
    apply Subtype.ext
    exact List.append_nil arrow.1
  assoc first second third := by
    apply Subtype.ext
    exact List.append_assoc first.1 second.1 third.1

/-- Query-tagged states for the category whose arrows are restricted to one
fixed ledger of stored bitemporal records. -/
def BitemporalLedgerState (A : Agent.{u})
    (_ledger : List (BitemporalAgentStep A))
    (_worldTime _knowledgeTime : ℕ) : Type u :=
  A.State

/-- The category of visible traces whose every record belongs to a fixed
ledger. Composition concatenates traces and preserves ledger membership. -/
instance bitemporalLedgerStateCategory
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ) :
    Category (BitemporalLedgerState A ledger worldTime knowledgeTime) where
  Hom source target :=
    {records : List (BitemporalAgentStep A) //
      BitemporalTraceAt A worldTime knowledgeTime source records target ∧
        ∀ record, record ∈ records → record ∈ ledger}
  id state := ⟨[], BitemporalTraceAt.nil state, by simp⟩
  comp first second :=
    ⟨first.1 ++ second.1,
      bitemporalTraceAt_append A first.2.1 second.2.1,
      by
        intro record hrecord
        rcases List.mem_append.mp hrecord with hfirst | hsecond
        · exact first.2.2 record hfirst
        · exact second.2.2 record hsecond⟩
  id_comp arrow := by
    apply Subtype.ext
    exact List.nil_append arrow.1
  comp_id arrow := by
    apply Subtype.ext
    exact List.append_nil arrow.1
  assoc first second third := by
    apply Subtype.ext
    exact List.append_assoc first.1 second.1 third.1

/-- Transport fixed-ledger arrows to a later world/knowledge query, provided
every ledger entry is still valid and unretracted there. The functor is the
categorical persistence map induced by endpoint-monotone visibility. -/
def bitemporalLedgerQueryFunctor
    (ledger : List (BitemporalAgentStep A))
    {worldTime knowledgeTime laterWorldTime laterKnowledgeTime : ℕ}
    (hworld : worldTime ≤ laterWorldTime)
    (hknowledge : knowledgeTime ≤ laterKnowledgeTime)
    (hends : ∀ record ∈ ledger,
      beforeOptionalEnd record.validUntil laterWorldTime ∧
        beforeOptionalEnd record.retractedAt laterKnowledgeTime) :
    BitemporalLedgerState A ledger worldTime knowledgeTime ⥤
      BitemporalLedgerState A ledger laterWorldTime laterKnowledgeTime where
  obj state := state
  map arrow := ⟨arrow.1,
    ⟨bitemporalTraceAt_mono_of_endpoints A arrow.2.1 hworld hknowledge
        (fun record hrecord => hends record (arrow.2.2 record hrecord)),
      arrow.2.2⟩⟩
  map_id state := by
    apply Subtype.ext
    rfl
  map_comp first second := by
    apply Subtype.ext
    rfl

/-- Forgetting ledger membership gives a functor to the category of all
query-visible bitemporal traces. -/
def includeBitemporalLedgerTraceCategory
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ) :
    BitemporalLedgerState A ledger worldTime knowledgeTime ⥤
      BitemporalState A worldTime knowledgeTime where
  obj state := state
  map arrow := ⟨arrow.1, arrow.2.1⟩
  map_id state := by
    apply Subtype.ext
    rfl
  map_comp first second := by
    apply Subtype.ext
    rfl

/-- The ledger-category inclusion is faithful because it retains the exact
record list on each arrow, forgetting only the proof of ledger membership. -/
instance includeBitemporalLedgerTraceCategoryFaithful
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ) :
    Functor.Faithful
      (includeBitemporalLedgerTraceCategory A ledger worldTime knowledgeTime) where
  map_injective := by
    intro X Y f g h
    have hrecords := congrArg (fun arrow => arrow.1) h
    change f.1 = g.1 at hrecords
    exact Subtype.ext hrecords

/-- Fixed-ledger reachability is inhabitedness of the corresponding hom in
the fixed-ledger trace category. -/
theorem bitemporalLedgerReachable_iff_nonempty_hom
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ)
    (source target : A.State) :
    BitemporalLedgerReachable A ledger worldTime knowledgeTime source target ↔
      Nonempty
        (@Quiver.Hom (BitemporalLedgerState A ledger worldTime knowledgeTime) _
          source target) := by
  constructor
  · rintro ⟨records, hmem, htrace⟩
    exact ⟨⟨records, htrace, hmem⟩⟩
  · rintro ⟨arrow⟩
    exact ⟨arrow.1, arrow.2.2, arrow.2.1⟩

/-- Forgetting temporal metadata and provenance sends each visible recorded
trace to the ordinary execution arrow with the same sequence of inputs. -/
def forgetBitemporalTrace (worldTime knowledgeTime : ℕ) :
    BitemporalState A worldTime knowledgeTime ⥤ A.State where
  obj state := state
  map arrow :=
    ⟨arrow.1.map (fun record => record.input),
      bitemporalTraceAt_runInputs A arrow.2⟩
  map_id state := by
    apply Subtype.ext
    rfl
  map_comp first second := by
    apply Subtype.ext
    change List.map (fun record => record.input) (first.1 ++ second.1) =
      List.map (fun record => record.input) first.1 ++
        List.map (fun record => record.input) second.1
    rw [List.map_append]

/-- The Curry–Howard interpretation of a transition-invariant proposition
restricts along the forgetful functor to visible bitemporal trace arrows.
Timestamp and provenance data remain on the arrows, but every ordinary trace
has an unbounded-record lift, so these unconstrained records do not remove
execution paths at a query. -/
def bitemporalTaskFunctor (worldTime knowledgeTime : ℕ)
    (Task : A.State → Prop)
    (preservesStep : ∀ s i, Task s → Task (A.step s i).1) :
    BitemporalState A worldTime knowledgeTime ⥤ Type :=
  forgetBitemporalTrace A worldTime knowledgeTime ⋙
    SelfReference.AgentTraceCategory.taskFunctor A Task preservesStep

/-- Restricting the ordinary bitemporal Curry–Howard task functor to
fixed-ledger arrows preserves the same task proofs along the smaller arrow
category. -/
def bitemporalLedgerTaskFunctor
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ)
    (Task : A.State → Prop)
    (preservesStep : ∀ s i, Task s → Task (A.step s i).1) :
    BitemporalLedgerState A ledger worldTime knowledgeTime ⥤ Type :=
  includeBitemporalLedgerTraceCategory A ledger worldTime knowledgeTime ⋙
    bitemporalTaskFunctor A worldTime knowledgeTime Task preservesStep

theorem traceReachable_refl (s : A.State) : TraceReachable A s s :=
  ⟨[], rfl⟩

theorem traceReachable_trans {s t r : A.State}
    (hst : TraceReachable A s t) (htr : TraceReachable A t r) :
    TraceReachable A s r := by
  obtain ⟨xs, hx⟩ := hst
  obtain ⟨ys, hy⟩ := htr
  refine ⟨xs ++ ys, ?_⟩
  rw [runInputs_append, hx, hy]

/-- A state encoding that sends every primitive agent transition to beta
reachability also sends every finite execution trace to beta reachability.
This is the exact homomorphism law needed to relate an agent graph to the
de Bruijn lambda-reduction graph; no concrete encoding is asserted here. -/
theorem betaStar_of_trace_encoding
    (encode : A.State → LambdaTerm)
    (mapsStep : ∀ s i,
      LambdaTerm.BetaStar (encode s) (encode (A.step s i).1))
    {s t : A.State} (h : TraceReachable A s t) :
    LambdaTerm.BetaStar (encode s) (encode t) := by
  have htrace : ∀ (s : A.State) (xs : List A.Input),
      LambdaTerm.BetaStar (encode s) (encode (runInputs A s xs)) := by
    intro s xs
    induction xs generalizing s with
    | nil => exact LambdaTerm.betaStar_refl (encode s)
    | cons i xs ih =>
        exact LambdaTerm.betaStar_trans (mapsStep s i) (ih (A.step s i).1)
  obtain ⟨xs, hxs⟩ := h
  rw [← hxs]
  exact htrace s xs

/-- The Alexandrov topology generated by the agent's reachability preorder.
Open sets are exactly those closed upward under finite execution. -/
def reachabilityTopology : TopologicalSpace A.State where
  IsOpen U := ∀ ⦃s t : A.State⦄, s ∈ U → TraceReachable A s t → t ∈ U
  isOpen_univ := by
    intro s t _ _
    trivial
  isOpen_inter := by
    intro U V hU hV s t hs hst
    exact ⟨hU hs.1 hst, hV hs.2 hst⟩
  isOpen_sUnion := by
    intro S hS s t hs hst
    rcases hs with ⟨U, hUS, hsU⟩
    exact ⟨U, hUS, hS U hUS hsU hst⟩

/-- The opens of the current existential bitemporal topology are exactly the
opens of ordinary execution reachability. -/
theorem bitemporalReachabilityTopology_isOpen_iff
    (worldTime knowledgeTime : ℕ) (U : Set A.State) :
    @IsOpen A.State (bitemporalReachabilityTopology A worldTime knowledgeTime) U ↔
      @IsOpen A.State (reachabilityTopology A) U := by
  change (∀ ⦃s t : A.State⦄, s ∈ U →
      BitemporalReachable A worldTime knowledgeTime s t → t ∈ U) ↔
    (∀ ⦃s t : A.State⦄, s ∈ U → TraceReachable A s t → t ∈ U)
  constructor
  · intro h s t hs hst
    exact h hs ((bitemporalReachable_iff_traceReachable A worldTime knowledgeTime s t).2 hst)
  · intro h s t hs hst
    exact h hs ((bitemporalReachable_iff_traceReachable A worldTime knowledgeTime s t).1 hst)

/-- Forgetting ledger metadata is continuous: a path allowed by the fixed
ledger is still an ordinary execution path. -/
theorem continuous_forgetBitemporalLedgerTopology
    (ledger : List (BitemporalAgentStep A)) (worldTime knowledgeTime : ℕ) :
    @Continuous A.State A.State
      (bitemporalLedgerReachabilityTopology A ledger worldTime knowledgeTime)
      (reachabilityTopology A) id := by
  rw [continuous_def]
  intro U hU
  change (∀ ⦃s t : A.State⦄, s ∈ U →
      BitemporalLedgerReachable A ledger worldTime knowledgeTime s t → t ∈ U)
  intro s t hs hst
  exact hU hs (traceReachable_of_bitemporalLedgerReachable A ledger worldTime knowledgeTime hst)

/-- Forgetting bitemporal provenance is continuous from the query-visible
reachability topology to the topology generated by all agent executions. -/
theorem continuous_forgetBitemporalTopology
    (worldTime knowledgeTime : ℕ) :
    @Continuous A.State A.State
      (bitemporalReachabilityTopology A worldTime knowledgeTime)
      (reachabilityTopology A) id := by
  rw [continuous_def]
  intro U hU
  change ∀ ⦃s t : A.State⦄, s ∈ U →
    BitemporalReachable A worldTime knowledgeTime s t → t ∈ U
  intro s t hs hst
  exact hU hs (traceReachable_of_bitemporalReachable A worldTime knowledgeTime hst)

/-- A state space equipped with its reachability topology, as an object of
Mathlib's category of topological spaces. -/
def stateSpace : TopCat.{u} :=
  letI := reachabilityTopology A
  TopCat.of A.State

/-- A state encoding that preserves each primitive step induces a genuine
functor from the agent's execution category to the beta-reduction preorder.
Thus states map to lambda terms and trace arrows map to beta-reachability
proofs, with identity and composition laws discharged by proof irrelevance
in the target preorder. -/
def traceEncodingFunctor
    (encode : A.State → LambdaTerm)
    (mapsStep : ∀ s i,
      LambdaTerm.BetaStar (encode s) (encode (A.step s i).1)) :
    A.State ⥤ LambdaTerm where
  obj := encode
  map f := homOfLE (betaStar_of_trace_encoding A encode mapsStep ⟨f.1, f.2⟩)
  map_id s := Subsingleton.elim _ _
  map_comp f g := Subsingleton.elim _ _

/-- A state encoding that preserves each primitive step is continuous from
the agent's forward-reachability topology to the beta-reduction Alexandrov
topology. This is the topological form of the same trace homomorphism. -/
theorem continuous_traceEncoding
    (encode : A.State → LambdaTerm)
    (mapsStep : ∀ s i,
      LambdaTerm.BetaStar (encode s) (encode (A.step s i).1)) :
    @Continuous A.State LambdaTerm (reachabilityTopology A)
      LambdaTerm.betaAlexandrovTopology encode := by
  rw [continuous_def]
  intro U hU
  change ∀ ⦃s t : A.State⦄, encode s ∈ U →
    TraceReachable A s t → encode t ∈ U
  intro s t hs hst
  exact (LambdaTerm.isBetaOpen_iff U).mp hU hs
    (betaStar_of_trace_encoding A encode mapsStep hst)

/-- Lift of the beta-reduction Alexandrov topology to the universe of the
agent state space. Its opens are exactly upward-closed sets for beta
reachability after forgetting the universe lift. -/
def betaReductionLiftTopology : TopologicalSpace (ULift.{u} LambdaTerm) where
  IsOpen U := ∀ ⦃s t : ULift.{u} LambdaTerm⦄,
    s ∈ U → LambdaTerm.BetaStar s.down t.down → t ∈ U
  isOpen_univ := by
    intro s t _ _
    trivial
  isOpen_inter := by
    intro U V hU hV s t hs hst
    exact ⟨hU hs.1 hst, hV hs.2 hst⟩
  isOpen_sUnion := by
    intro S hS s t hs hst
    rcases hs with ⟨U, hUS, hsU⟩
    exact ⟨U, hUS, hS U hUS hsU hst⟩

/-- Lambda terms equipped with the lifted beta-reduction topology. -/
def betaReductionSpace : TopCat.{u} := by
  letI := betaReductionLiftTopology
  exact TopCat.of (ULift.{u} LambdaTerm)

/-- The encoded state map as a morphism in `TopCat`, with its topologies
fixed to forward reachability and beta reduction respectively. -/
def traceEncodingTopologicalMap
    (encode : A.State → LambdaTerm)
    (mapsStep : ∀ s i,
      LambdaTerm.BetaStar (encode s) (encode (A.step s i).1)) :
    stateSpace A ⟶ betaReductionSpace := by
  letI := reachabilityTopology A
  letI := betaReductionLiftTopology
  exact TopCat.ofHom <| ContinuousMap.mk (fun s => ULift.up (encode s)) (by
    rw [continuous_def]
    intro U hU
    have hU' : ∀ ⦃s t : ULift.{u} LambdaTerm⦄,
        s ∈ U → LambdaTerm.BetaStar s.down t.down → t ∈ U := hU
    change ∀ ⦃s t : A.State⦄,
      ULift.up (encode s) ∈ U → TraceReachable A s t → ULift.up (encode t) ∈ U
    intro s t hs hst
    exact hU' hs (betaStar_of_trace_encoding A encode mapsStep hst))

/-- The proof semantics and lambda-reduction semantics combine into one
functor: each agent state carries both its task-proof type and its encoded
lambda term, while every execution transports both components. -/
def proofAndReductionFunctor
    (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1)
    (encode : A.State → LambdaTerm)
    (mapsStep : ∀ s i,
      LambdaTerm.BetaStar (encode s) (encode (A.step s i).1)) :
    A.State ⥤ Type × LambdaTerm where
  obj s := ((taskFunctor A Task preserves).obj s, encode s)
  map f := ((taskFunctor A Task preserves).map f,
    (traceEncodingFunctor A encode mapsStep).map f)
  map_id s := by
    apply Prod.ext
    · exact (taskFunctor A Task preserves).map_id s
    · exact (traceEncodingFunctor A encode mapsStep).map_id s
  map_comp f g := by
    apply Prod.ext
    · exact (taskFunctor A Task preserves).map_comp f g
    · exact (traceEncodingFunctor A encode mapsStep).map_comp f g

/-- The forward cone from a state in the trace-reachability relation. -/
def reachableCone (s : A.State) : Set A.State :=
  {t | TraceReachable A s t}

/-- A forward-reachable cone is open in the state reachability topology. -/
theorem isOpen_reachableCone (s : A.State) :
    @IsOpen A.State (reachabilityTopology A) (reachableCone A s) := by
  intro t r htr htrr
  exact traceReachable_trans A htr htrr

/-- The forward cone is the least open neighborhood of its initial state:
every open set containing `s` contains every state reachable from `s`. -/
theorem reachableCone_minimal_open (s : A.State) (U : Set A.State)
    (hU : @IsOpen A.State (reachabilityTopology A) U) (hs : s ∈ U) :
    reachableCone A s ⊆ U := by
  intro t hst
  exact hU hs hst

/-- Open-neighbourhood specialization in the agent reachability topology. -/
def ReachabilitySpecializes (s t : A.State) : Prop :=
  ∀ U : Set A.State, @IsOpen A.State (reachabilityTopology A) U →
    s ∈ U → t ∈ U

/-- The topology recovers the execution preorder exactly: a state lies in
every open neighbourhood of `s` iff some finite trace takes `s` to it. -/
theorem reachabilitySpecializes_iff_traceReachable (s t : A.State) :
    ReachabilitySpecializes A s t ↔ TraceReachable A s t := by
  constructor
  · intro h
    exact h (reachableCone A s) (isOpen_reachableCone A s)
      (traceReachable_refl A s)
  · intro h U hU hs
    exact hU hs h

/-- The states satisfying a Curry–Howard invariant. -/
def taskRegion (Task : A.State → Prop) : Set A.State :=
  {s | Task s}

/-- States where the Curry–Howard proof object assigned by `taskFunctor` is
inhabited. -/
def taskProofSupport (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1) : Set A.State :=
  {s | Nonempty ((taskFunctor A Task preserves).obj s)}

/-- The proof-valued functor's support is exactly the state set described by
the underlying proposition. -/
theorem taskProofSupport_eq_taskRegion (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1) :
    taskProofSupport A Task preserves = taskRegion A Task := by
  ext s
  change Nonempty (PLift (Task s)) ↔ Task s
  constructor
  · rintro ⟨proof⟩
    exact proof.down
  · intro proof
    exact ⟨PLift.up proof⟩

/-- In the reachability Alexandrov topology, a task proposition is open
exactly when its proofs are preserved by every primitive transition. This
identifies transition-invariant propositions with open regions of agent
state space, while `AgentTraceCategory.taskFunctor` retains the proof terms
transported along execution arrows. -/
theorem taskRegion_isOpen_iff (Task : A.State → Prop) :
    @IsOpen A.State (reachabilityTopology A) (taskRegion A Task) ↔
      ∀ s i, Task s → Task (A.step s i).1 := by
  constructor
  · intro hopen s i hs
    have hreach : TraceReachable A s (A.step s i).1 := by
      exact ⟨[i], rfl⟩
    exact hopen hs hreach
  · intro preserves
    intro s t hs hst
    obtain ⟨xs, hxs⟩ := hst
    rw [← hxs]
    exact task_preserved_by_trace A Task preserves s xs hs

/-- The set of states carrying a proof of the invariant is open exactly when
the invariant is stable under every primitive execution step. -/
theorem taskProofSupport_isOpen_iff (Task : A.State → Prop)
    (preserves : ∀ s i, Task s → Task (A.step s i).1) :
    @IsOpen A.State (reachabilityTopology A) (taskProofSupport A Task preserves) ↔
      ∀ s i, Task s → Task (A.step s i).1 := by
  rw [taskProofSupport_eq_taskRegion]
  exact taskRegion_isOpen_iff A Task

/-- States reachable from `s` using at most `n` input steps. -/
def boundedReachable (s : A.State) (n : ℕ) : Set A.State :=
  {t | ∃ xs : List A.Input, xs.length ≤ n ∧ runInputs A s xs = t}

/-- Increasing the trace horizon preserves every previously reachable state. -/
theorem boundedReachable_mono (s : A.State) {m n : ℕ} (hmn : m ≤ n) :
    boundedReachable A s m ⊆ boundedReachable A s n := by
  rintro t ⟨xs, hlen, hx⟩
  exact ⟨xs, hlen.trans hmn, hx⟩

/-- Every state in the forward cone appears at some finite trace horizon. -/
theorem reachableCone_eq_iUnion_bounded (s : A.State) :
    reachableCone A s = ⋃ n : ℕ, boundedReachable A s n := by
  ext t
  constructor
  · rintro ⟨xs, hx⟩
    exact Set.mem_iUnion.mpr ⟨xs.length, xs, Nat.le_refl _, hx⟩
  · intro ht
    rcases Set.mem_iUnion.mp ht with ⟨n, xs, _hlen, hx⟩
    exact ⟨xs, hx⟩

/-- The carrier at horizon `n`, with its subspace topology. -/
local notation "Horizon" A':arg s:arg n:arg =>
  {t : Agent.State A' // t ∈ boundedReachable A' s n}

/-- A bounded horizon as a topological subspace of the agent's state space. -/
def horizonSpace (s : A.State) (n : ℕ) : TopCat.{u} := by
  letI := reachabilityTopology A
  exact TopCat.of (Horizon A s n)

/-- Continuous inclusion from one horizon to the next. -/
def horizonSucc (s : A.State) (n : ℕ) :
    horizonSpace A s n ⟶ horizonSpace A s (n + 1) := by
  letI := reachabilityTopology A
  exact TopCat.ofHom <| ContinuousMap.mk
    (fun x : Horizon A s n =>
      (⟨x.1, boundedReachable_mono A s (Nat.le_succ n) x.2⟩ : Horizon A s (n + 1)))
    (Continuous.subtype_mk continuous_subtype_val (by
      intro x
      exact boundedReachable_mono A s (Nat.le_succ n) x.2))

/-- The `TopCat`-valued persistence object of bounded-horizon state
reachability. Each bonding map is the canonical inclusion; no homology or
barcode is computed by this diagram alone. -/
def horizonDiagram (s : A.State) : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (fun n => horizonSucc A s n)

/-- The degree-`k` singular homology of each bounded execution horizon,
with integer coefficients. The transition maps are induced functorially by
the inclusions of horizons. Thus this is a persistence module in the
category of abelian groups, rather than only a filtration of spaces. -/
noncomputable def horizonHomologyDiagram (s : A.State) (k : ℕ) :
    ℕ ⥤ AddCommGrpCat.{u} :=
  horizonDiagram A s ⋙
  (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
      (AddCommGrpCat.of (ULift.{u} ℤ))

@[simp] theorem horizonDiagram_obj (s : A.State) (n : ℕ) :
    (horizonDiagram A s).obj n = horizonSpace A s n := rfl

@[simp] theorem horizonHomologyDiagram_obj (s : A.State) (k n : ℕ) :
    (horizonHomologyDiagram A s k).obj n =
      ((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj (horizonSpace A s n) := rfl

@[simp] theorem horizonHomologyDiagram_map (s : A.State) (k : ℕ)
    {m n : ℕ} (f : m ⟶ n) :
    (horizonHomologyDiagram A s k).map f =
      ((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1} AddCommGrpCat.{u} k).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).map ((horizonDiagram A s).map f) := rfl

@[simp] theorem horizonSucc_apply (s : A.State) (n : ℕ)
    (x : Horizon A s n) :
    (horizonSucc A s n).hom x =
      ⟨x.1, boundedReachable_mono A s (Nat.le_succ n) x.2⟩ :=
  rfl

/-- A transition-preserving agent morphism transports finite reachability
traces, so its state map is continuous for the reachability topologies. -/
theorem continuous_stateMap {B : Agent.{u}} (f : AgentMorphism A B) :
    @Continuous A.State B.State (reachabilityTopology A)
      (reachabilityTopology B) f.stateMap := by
  rw [continuous_def]
  intro U hU
  change ∀ ⦃s t : A.State⦄, f.stateMap s ∈ U →
    TraceReachable A s t → f.stateMap t ∈ U
  intro s t hs hst
  apply hU hs
  obtain ⟨xs, hxs⟩ := hst
  refine ⟨xs.map f.inputMap, ?_⟩
  rw [runInputs_map A f.stateMap f.inputMap s xs (by
    intro s i
    exact congrArg Prod.fst (f.step_commutes s i))]
  exact congrArg f.stateMap hxs

/-- The construction is functorial: an agent is sent to its reachability
topology, and a transition-preserving morphism to its continuous state map. -/
def stateReachabilityFunctor : Agent.{u} ⥤ TopCat.{u} where
  obj A := stateSpace A
  map {A₁ B₁} f := by
    letI := reachabilityTopology A₁
    letI := reachabilityTopology B₁
    exact TopCat.ofHom <| ContinuousMap.mk f.stateMap (continuous_stateMap A₁ f)
  map_id A := by
    letI := reachabilityTopology A
    ext s
    rfl
  map_comp {A B C} f g := by
    letI := reachabilityTopology A
    letI := reachabilityTopology B
    letI := reachabilityTopology C
    ext s
    rfl

end SelfReference.AgentMemoryTopology
