/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryTopology
import SelfReference.AgentMemoryRipsHomotopy
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Geometry.Convex.ConvexSpace.Module
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Data.Fin.Tuple.Sort

set_option autoImplicit false

/-!
# Geometric Vietoris–Rips realization and equivalence with the face-poset nerve

For a `PreAbstractSimplicialComplex V`, its geometric realization carrier
`simplicialComplexGeometricSpace K` consists of finitely supported probability
distributions `w : Convexity.StdSimplex ℝ V` whose support is a face of `K`,
equipped with the subspace topology inherited from `Convexity.StdSimplex.topologicalSpace ℝ V`.
This carrier is explicitly identified with Mathlib's `Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K`
via an equivalence on `V →₀ ℝ` and, for `[Fintype V]`, a homeomorphism onto the
Euclidean subspace of `V → ℝ`.

For a finite metric point cloud `(vertices, encode)` in a pseudometric space `X`,
the scale-indexed geometric Rips spaces form a functor `memoryRipsGeometricFiltration`
into `TopCat.{u}` compatible with vertex inclusions and encoding perturbations.

We construct the canonical barycentric realization map
`faceNerveRealizationToGeometric : |nerve (facePoset K)| ⟶ simplicialComplexGeometricSpace K`
and prove that for `memoryRipsComplex vertices encode scale` it is a homeomorphism
(`memoryRipsFaceNerve_homeomorph_geometric`), yielding a natural isomorphism in
`ℝ≥0 ⥤ TopCat.{u}` (`memoryRipsFaceNerveFiltration_toTop_natIso_geometric`),
a natural isomorphism of singular homology persistence modules
(`memoryRipsFaceNerveToTopHomology_natIso_geometric`), and contractibility above
the point-cloud diameter (`memoryRipsGeometricRealization_contractible_of_diameter_le`
and `memoryRipsFaceNerve_toTop_contractible_of_diameter_le`).

Note: `memoryRipsFaceNerveHomology` uses simplicial homology `SSet.homology` of the
nerve, whereas `memoryRipsFaceNerveToTopHomology_natIso_geometric` compares the
singular homology `AlgebraicTopology.singularHomologyFunctor` of `|nerve|` and of
`memoryRipsGeometricFiltration`; no external `SSet.homology ≅ singularHomology |·|`
comparison theorem is asserted here.
-/

namespace SelfReference.AgentMemoryTopology.PointCloud

local notation "memoryRipsFacePoset" vertices:arg encode:arg scale:arg =>
  {σ : Finset _ // σ ∈ memoryRipsComplex vertices encode scale}

open CategoryTheory Limits Convexity Opposite
open scoped Simplicial NNReal

universe u v

/-! ## Part 1: Geometric Realization Carrier & Connection to `onFinsupp` -/

section GeometricCarrier

/-- The geometric realization of a pre-abstract simplicial complex `K` on `V`,
built as the subspace of `Convexity.StdSimplex ℝ V` consisting of weight
distributions whose support is a face of `K`. -/
noncomputable def simplicialComplexGeometricSpace {V : Type u}
    (K : PreAbstractSimplicialComplex V) : TopCat.{u} :=
  TopCat.of {w : Convexity.StdSimplex ℝ V // w.weights.support ∈ K.faces}

private theorem mem_faces_nonempty {V : Type*} {K : PreAbstractSimplicialComplex V}
    {σ : Finset V} (hσ : σ ∈ K.faces) : σ.Nonempty :=
  (K.isRelLowerSet_faces hσ).1

private theorem mem_faces_down {V : Type*} {K : PreAbstractSimplicialComplex V}
    {σ τ : Finset V} (hσ : σ ∈ K.faces) (hτσ : τ ⊆ σ) (hτ : τ.Nonempty) :
    τ ∈ K.faces :=
  (K.isRelLowerSet_faces hσ).2 hτσ hτ

/-- The canonical inclusion in `TopCat` induced by a subcomplex relation `K ≤ L`. -/
noncomputable def simplicialComplexGeometricMap {V : Type u}
    {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L) :
    simplicialComplexGeometricSpace K ⟶ simplicialComplexGeometricSpace L :=
  TopCat.ofHom
    ⟨fun w => ⟨w.1, hKL w.2⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩

@[simp]
theorem simplicialComplexGeometricMap_apply {V : Type u}
    {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L)
    (w : simplicialComplexGeometricSpace K) :
    (simplicialComplexGeometricMap hKL w).1 = w.1 := rfl

private theorem weights_mem_onFinsupp_space {V : Type u} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} (w : Convexity.StdSimplex ℝ V)
    (hw : w.weights.support ∈ K.faces) :
    w.weights ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  refine ⟨w.weights.support.image (fun i => Finsupp.single i (1 : ℝ)), ?_, ?_⟩
  · exact ⟨w.weights.support, hw, rfl⟩
  · have hsum1 : ∑ i ∈ w.weights.support, w.weights i = 1 := by
      simpa [Finsupp.sum] using w.total
    have hcm :
        w.weights = w.weights.support.centerMass w.weights
          (fun i => Finsupp.single i (1 : ℝ)) := by
      rw [Finset.centerMass, hsum1, inv_one, one_smul]
      ext j
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases hj : j ∈ w.weights.support
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · intro hnot
          exact (hnot hj).elim
      · rw [Finsupp.notMem_support_iff.mp hj]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [hij]
    have hmem :
        w.weights.support.centerMass w.weights (fun i => Finsupp.single i (1 : ℝ)) ∈
          _root_.convexHull ℝ
            (w.weights.support.image (fun i => Finsupp.single i (1 : ℝ)) : Set (V →₀ ℝ)) :=
      Finset.centerMass_mem_convexHull w.weights.support
        (fun i _ => w.nonneg i) (by rw [hsum1]; exact zero_lt_one)
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    rwa [← hcm] at hmem

private theorem exists_stdSimplex_of_mem_onFinsupp_space {V : Type u} [DecidableEq V]
    {K : PreAbstractSimplicialComplex V} {x : V →₀ ℝ}
    (hx : x ∈ (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space) :
    0 ≤ x ∧ x.sum (fun _ r => r) = 1 ∧ x.support ∈ K.faces := by
  rw [Geometry.SimplicialComplex.mem_space_iff] at hx
  rcases hx with ⟨s, hs, hxs⟩
  change s ∈ (K.map (fun i => Finsupp.single i (1 : ℝ))).faces at hs
  rcases hs with ⟨σ, hσ, rfl⟩
  rw [Finset.mem_convexHull'] at hxs
  rcases hxs with ⟨c, hc0, hc1, rfl⟩
  have hsingle_inj : Function.Injective (fun i : V => Finsupp.single i (1 : ℝ)) :=
    Finsupp.single_left_injective one_ne_zero
  have hx_nonneg : 0 ≤ ∑ y ∈ σ.image (fun i => Finsupp.single i (1 : ℝ)), c y • y := by
    intro v
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_nonneg fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    refine mul_nonneg (hc0 _ hy) ?_
    by_cases hi : i = v <;> simp [hi]
  have hx_sum :
      (∑ y ∈ σ.image (fun i => Finsupp.single i (1 : ℝ)), c y • y).sum (fun _ r => r) = 1 := by
    rw [Finset.sum_image (fun a _ b _ hab => hsingle_inj hab)]
    rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have hterm :
        (∑ i ∈ σ, (c (Finsupp.single i (1 : ℝ)) • Finsupp.single i (1 : ℝ)).sum (fun _ r => r)) =
          ∑ i ∈ σ, c (Finsupp.single i (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_single_index (by simp)]
      exact mul_one _
    rw [hterm, ← Finset.sum_image (fun a _ b _ hab => hsingle_inj hab)]
    exact hc1
  have hx_support_sub :
      (∑ y ∈ σ.image (fun i => Finsupp.single i (1 : ℝ)), c y • y).support ⊆ σ := by
    intro v hv
    rw [Finsupp.mem_support_iff] at hv
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul] at hv
    obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    by_cases hiv : i = v
    · exact hiv ▸ hi
    · exfalso
      apply hy0
      rw [Finsupp.single_eq_of_ne (Ne.symm hiv), mul_zero]
  have hx_support_ne :
      (∑ y ∈ σ.image (fun i => Finsupp.single i (1 : ℝ)), c y • y).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hzero : (∑ y ∈ σ.image (fun i => Finsupp.single i (1 : ℝ)), c y • y) = 0 :=
      Finsupp.support_eq_empty.mp hemp
    rw [hzero, Finsupp.sum_zero_index] at hx_sum
    exact zero_ne_one hx_sum
  exact ⟨hx_nonneg, hx_sum, mem_faces_down hσ hx_support_sub hx_support_ne⟩

/-- Exact carrier equivalence between `simplicialComplexGeometricSpace K` and
Mathlib's `Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K`. -/
noncomputable def simplicialComplexGeometricSpace_equiv_onFinsupp
    {V : Type u} [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    simplicialComplexGeometricSpace K ≃
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space where
  toFun w := ⟨w.1.weights, weights_mem_onFinsupp_space w.1 w.2⟩
  invFun x :=
    let hx := exists_stdSimplex_of_mem_onFinsupp_space x.2
    ⟨⟨x.1, hx.1, hx.2.1⟩, hx.2.2⟩
  left_inv w := by
    apply Subtype.ext
    ext v
    rfl
  right_inv x := by
    apply Subtype.ext
    rfl

/-- For finite vertex types, `simplicialComplexGeometricSpace K` is homeomorphic
to the corresponding Euclidean subspace of `V → ℝ` determined by
`Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K`. -/
noncomputable def simplicialComplexGeometricSpace_homeomorph_onFinsupp
    {V : Type u} [Fintype V] [DecidableEq V] (K : PreAbstractSimplicialComplex V) :
    simplicialComplexGeometricSpace K ≃ₜ
      {f : V → ℝ //
        Finsupp.equivFunOnFinite.symm f ∈
          (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space} :=
  let e : simplicialComplexGeometricSpace K ≃
      {f : V → ℝ //
        Finsupp.equivFunOnFinite.symm f ∈
          (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) K).space} :=
    (simplicialComplexGeometricSpace_equiv_onFinsupp K).trans
      { toFun := fun x => ⟨x.1, by simp [x.2]⟩
        invFun := fun f => ⟨Finsupp.equivFunOnFinite.symm f.1, f.2⟩
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun f => by apply Subtype.ext; ext v; rfl }
  let emb := Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ V
  { toEquiv := e
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact emb.continuous.comp continuous_subtype_val
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      rw [emb.isEmbedding.continuous_iff]
      exact continuous_subtype_val }

/-- The geometric realization of the Vietoris–Rips complex of `(vertices, encode)`
at scale `scale`. -/
noncomputable def memoryRipsGeometricRealization
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) : TopCat.{u} :=
  simplicialComplexGeometricSpace (memoryRipsComplex vertices encode scale)

/-- The scale-indexed geometric Vietoris–Rips filtration in `TopCat.{u}`. -/
noncomputable def memoryRipsGeometricFiltration
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) : ℝ≥0 ⥤ TopCat.{u} where
  obj scale := memoryRipsGeometricRealization vertices encode scale
  map f := simplicialComplexGeometricMap (memoryRipsComplex_mono vertices encode (leOfHom f))
  map_id _ := by ext w; rfl
  map_comp _ _ := by ext w; rfl

/-- Vertex inclusion induces a natural transformation between the geometric
Vietoris–Rips filtrations. -/
noncomputable def memoryRipsGeometricFiltration_vertex_inclusion
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    {vertices largerVertices : Finset V} (encode : V → X)
    (hvertices : vertices ⊆ largerVertices) :
    memoryRipsGeometricFiltration vertices encode ⟶
      memoryRipsGeometricFiltration largerVertices encode where
  app scale :=
    simplicialComplexGeometricMap
      (memoryRipsComplex_mono_vertices encode scale hvertices)
  naturality _ _ _ := by ext w; rfl

/-- Vertex-inclusion maps on geometric Vietoris–Rips filtrations compose coherently. -/
theorem memoryRipsGeometricFiltration_vertex_inclusion_comp
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    {vertices middleVertices largerVertices : Finset V}
    (encode : V → X) (h₁ : vertices ⊆ middleVertices)
    (h₂ : middleVertices ⊆ largerVertices) :
    memoryRipsGeometricFiltration_vertex_inclusion encode
        (Finset.Subset.trans h₁ h₂) =
      memoryRipsGeometricFiltration_vertex_inclusion encode h₁ ≫
        memoryRipsGeometricFiltration_vertex_inclusion encode h₂ := by
  apply NatTrans.ext
  funext scale
  ext w
  rfl

/-- An `ε`-perturbation of the metric encoding induces a natural transformation
between the geometric Vietoris–Rips filtrations after the `2ε` scale shift. -/
noncomputable def memoryRipsGeometricFiltration_perturbation
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    memoryRipsGeometricFiltration vertices encode ⟶
      memoryRipsScaleShift ε ⋙ memoryRipsGeometricFiltration vertices other where
  app r :=
    simplicialComplexGeometricMap
      (memoryRipsComplex_mono_encode_perturbation
        (r := r) (ε := ε) vertices encode other hclose)
  naturality _ _ _ := by ext w; rfl

/-- The two geometric perturbation maps compose at each scale `r` to the
ordinary `4ε` filtration inclusion. -/
theorem memoryRipsGeometric_perturbation_roundTrip
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (r ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    (memoryRipsGeometricFiltration_perturbation
        vertices encode other ε hclose).app r ≫
      (memoryRipsGeometricFiltration_perturbation
        vertices other encode ε
        (fun x hx => by simpa [dist_comm] using hclose x hx)).app (r + 2 * ε) =
      (memoryRipsGeometricFiltration vertices encode).map
        (homOfLE (show r ≤ (r + 2 * ε) + 2 * ε from by
          exact (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)).trans
            (le_add_of_nonneg_right (show 0 ≤ 2 * ε by positivity)))) := by
  ext w
  rfl

end GeometricCarrier

/-! ## Part 2: Canonical Barycentric Realization Map `Φ` -/

section BarycentricMap

private def nerveAt {P : Type u} [PartialOrder P] {n : ℕ}
    (s : (nerve P).obj (op ⦋n⦌)) : ComposableArrows P n := s

private lemma weights_iConvexComb' {R I J : Type*} [PartialOrder R] [Semiring R]
    [IsStrictOrderedRing R] (w : Convexity.StdSimplex R I) (f : I → Convexity.StdSimplex R J) :
    (w.iConvexComb f).weights = w.weights.sum (fun i r => r • (f i).weights) := by
  simp [Convexity.iConvexComb, Convexity.StdSimplex.weights_sConvexComb,
    Finsupp.sum_mapDomain_index, add_smul]

/-- The convex combination of face barycenters associated to an `n`-simplex
of the face-poset nerve and barycentric weights `t : StdSimplex ℝ (Fin (n + 1))`. -/
noncomputable def faceNerveBarycentricEval {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) : Convexity.StdSimplex ℝ V :=
  t.iConvexComb (fun i =>
    Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt s).obj i).1
      (mem_faces_nonempty ((nerveAt s).obj i).2))

@[simp]
theorem faceNerveBarycentricEval_weights_apply {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) (v : V) :
    (faceNerveBarycentricEval K s t).weights v =
      ∑ i : Fin (n + 1),
        t.weights i *
          (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt s).obj i).1
            (mem_faces_nonempty ((nerveAt s).obj i).2)).weights v := by
  unfold faceNerveBarycentricEval
  rw [weights_iConvexComb']
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]

private theorem faceNerveBarycentricEval_support_subset_last {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (faceNerveBarycentricEval K s t).weights.support ⊆ ((nerveAt s).obj (Fin.last n)).1 := by
  classical
  intro v hv
  rw [Finsupp.mem_support_iff, faceNerveBarycentricEval_weights_apply] at hv
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hv_mem : v ∈ ((nerveAt s).obj i).1 := by
    by_contra hnot
    apply hi
    rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hnot, mul_zero]
  exact (nerveAt s).monotone (Fin.le_last i) hv_mem

private theorem faceNerveBarycentricEval_support_mem {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (faceNerveBarycentricEval K s t).weights.support ∈ K.faces :=
  mem_faces_down ((nerveAt s).obj (Fin.last n)).2
    (faceNerveBarycentricEval_support_subset_last K s t)
    (Convexity.StdSimplex.support_weights_nonempty _)

private theorem faceNerveBarycentricEval_continuous {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌)) :
    Continuous (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) =>
      (⟨faceNerveBarycentricEval K s t,
        faceNerveBarycentricEval_support_mem K s t⟩ :
        simplicialComplexGeometricSpace K)) := by
  classical
  refine Continuous.subtype_mk ?_ _
  let σn : Finset V := ((nerveAt s).obj (Fin.last n)).1
  let lift : Convexity.StdSimplex ℝ (Fin (n + 1)) → Convexity.StdSimplex ℝ σn :=
    fun t =>
      { weights :=
          ∑ i : Fin (n + 1),
            t.weights i •
              (Finset.sum ((nerveAt s).obj i).1.attach (fun x =>
                Finsupp.single
                  (⟨x.1, (nerveAt s).monotone (Fin.le_last i) x.2⟩ : σn)
                  ((((nerveAt s).obj i).1.card : ℝ)⁻¹)))
        nonneg := by
          intro x
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
          refine Finset.sum_nonneg fun i _ => mul_nonneg (t.nonneg i) ?_
          refine Finset.sum_nonneg fun y _ => ?_
          by_cases h : (⟨y.1, (nerveAt s).monotone (Fin.le_last i) y.2⟩ : σn) = x <;> simp [h]
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          have hcard : ∀ i : Fin (n + 1),
              ∑ x : σn, (t.weights i •
                (Finset.sum ((nerveAt s).obj i).1.attach (fun y =>
                  Finsupp.single
                    (⟨y.1, (nerveAt s).monotone (Fin.le_last i) y.2⟩ : σn)
                    ((((nerveAt s).obj i).1.card : ℝ)⁻¹)))) x =
                t.weights i := by
            intro i
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
              ← Finset.mul_sum]
            rw [Finset.sum_comm]
            have hinner : ∀ z ∈ ((nerveAt s).obj i).1.attach,
                (∑ x : σn,
                  if (⟨z.1, (nerveAt s).monotone (Fin.le_last i) z.2⟩ : σn) = x then
                    (((nerveAt s).obj i).1.card : ℝ)⁻¹ else 0) =
                  (((nerveAt s).obj i).1.card : ℝ)⁻¹ := by
              intro z _
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_attach,
              nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr
                (Finset.card_ne_zero.mpr (mem_faces_nonempty ((nerveAt s).obj i).2))),
              mul_one]
          change ∑ x : σn, (∑ i : Fin (n + 1), t.weights i •
            (Finset.sum ((nerveAt s).obj i).1.attach (fun y =>
              Finsupp.single
                (⟨y.1, (nerveAt s).monotone (Fin.le_last i) y.2⟩ : σn)
                ((((nerveAt s).obj i).1.card : ℝ)⁻¹)))) x = 1
          simp_rw [Finsupp.coe_finsetSum, Finset.sum_apply]
          rw [Finset.sum_comm]
          simp_rw [hcard]
          exact t.total_of_fintype }
  have hfactor : (fun t => faceNerveBarycentricEval K s t) =
      Convexity.StdSimplex.map Subtype.val ∘ lift := by
    ext t v
    simp only [Function.comp_apply, faceNerveBarycentricEval_weights_apply,
      Convexity.StdSimplex.weights_map, lift]
    rw [Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapDomain_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    ext i
    congr 1
    rw [Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_single,
      Convexity.StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    rw [← Finset.sum_attach ((nerveAt s).obj i).1
      (fun x => (Finsupp.single x (((nerveAt s).obj i).1.card : ℝ)⁻¹) v)]
  change Continuous (fun t => faceNerveBarycentricEval K s t)
  rw [hfactor]
  refine (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : σn → V)).comp ?_
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ σn).continuous_iff,
    continuous_pi_iff]
  intro x
  change Continuous (fun t => (lift t).weights x)
  have hx_eq : (fun t : Convexity.StdSimplex ℝ (Fin (n + 1)) => (lift t).weights x) =
      fun t => ∑ i : Fin (n + 1), t.weights i *
        (Finset.sum ((nerveAt s).obj i).1.attach (fun y =>
          Finsupp.single (⟨y.1, (nerveAt s).monotone (Fin.le_last i) y.2⟩ : σn)
            ((((nerveAt s).obj i).1.card : ℝ)⁻¹))) x := by
    ext t
    simp [lift]
  rw [hx_eq]
  exact continuous_finsetSum Finset.univ fun i _ =>
    (Convexity.StdSimplex.continuous_weights_apply ℝ i).mul continuous_const

/-- The canonical simplicial map from the nerve of the face poset of `K` into
the singular simplicial set of `simplicialComplexGeometricSpace K`, sending an
`n`-chain of faces to the affine barycentric map on `StdSimplex ℝ (Fin (n + 1))`. -/
noncomputable def faceNerveToSingularGeometric {V : Type u}
    (K : PreAbstractSimplicialComplex V) :
    PartOrd.nerveFunctor.obj (PartOrd.of {σ : Finset V // σ ∈ K.faces}) ⟶
      TopCat.toSSet.obj (simplicialComplexGeometricSpace K) where
  app Δ := TypeCat.ofHom fun s =>
    (TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace K) Δ).symm
      ⟨fun t => ⟨faceNerveBarycentricEval K s t,
          faceNerveBarycentricEval_support_mem K s t⟩,
        faceNerveBarycentricEval_continuous K s⟩
  naturality Δ Δ' f := by
    ext s
    let fs : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op Δ'.unop) :=
      (PartOrd.nerveFunctor.obj (PartOrd.of {σ : Finset V // σ ∈ K.faces})).map f s
    have hRHS :
        (TopCat.toSSet.obj (simplicialComplexGeometricSpace K)).map f
            ((TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace K) Δ).symm
              ⟨fun t => ⟨faceNerveBarycentricEval K s t,
                  faceNerveBarycentricEval_support_mem K s t⟩,
                faceNerveBarycentricEval_continuous K s⟩) =
          (TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace K) Δ').symm
            (ContinuousMap.comp
              ⟨fun t => ⟨faceNerveBarycentricEval K s t,
                  faceNerveBarycentricEval_support_mem K s t⟩,
                faceNerveBarycentricEval_continuous K s⟩
              ⟨Convexity.StdSimplex.map f.unop, Convexity.StdSimplex.continuous_map ℝ _⟩) := by
      have hf : f = (Quiver.Hom.op f.unop : op Δ.unop ⟶ op Δ'.unop) := rfl
      rw [hf]
      exact TopCat.toSSetObjEquiv_symm_naturality f.unop _
    change (TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace K) Δ').symm
        ⟨fun t => ⟨faceNerveBarycentricEval K fs t,
            faceNerveBarycentricEval_support_mem K fs t⟩,
          faceNerveBarycentricEval_continuous K fs⟩ =
      (TopCat.toSSet.obj (simplicialComplexGeometricSpace K)).map f
        ((TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace K) Δ).symm
          ⟨fun t => ⟨faceNerveBarycentricEval K s t,
              faceNerveBarycentricEval_support_mem K s t⟩,
            faceNerveBarycentricEval_continuous K s⟩)
    rw [hRHS]
    apply congrArg (TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace K) Δ').symm
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    ext v
    change (faceNerveBarycentricEval K fs t).weights v =
      (faceNerveBarycentricEval K s (Convexity.StdSimplex.map f.unop t)).weights v
    rw [faceNerveBarycentricEval_weights_apply]
    have hmap : ∀ i, (nerveAt fs).obj i = (nerveAt s).obj (f.unop i) := fun _ => rfl
    have hsum :
        (∑ i : Fin (Δ'.unop.len + 1),
          t.weights i *
            (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt fs).obj i).1
              (mem_faces_nonempty ((nerveAt fs).obj i).2)).weights v) =
        ∑ i : Fin (Δ'.unop.len + 1),
          t.weights i *
            (Convexity.StdSimplex.subBarycenter (K := ℝ)
              ((nerveAt s).obj (f.unop i)).1
              (mem_faces_nonempty ((nerveAt s).obj (f.unop i)).2)).weights v := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hmap]
    rw [hsum]
    unfold faceNerveBarycentricEval
    rw [weights_iConvexComb', Convexity.StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]),
      Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]

/-- The canonical continuous realization map `Φ` from the geometric realization
of the face-poset nerve `|nerve (facePoset K)|` to `simplicialComplexGeometricSpace K`. -/
noncomputable def faceNerveRealizationToGeometric {V : Type u}
    (K : PreAbstractSimplicialComplex V) :
    |(PartOrd.nerveFunctor.obj (PartOrd.of {σ : Finset V // σ ∈ K.faces}))| ⟶
      simplicialComplexGeometricSpace K :=
  (sSetTopAdj.homEquiv _ _).symm (faceNerveToSingularGeometric K)

/-- An inclusion of pre-abstract simplicial complexes `K ≤ L` induces a natural
order map on face posets. -/
def facePosetHomOfLE {V : Type u} {K L : PreAbstractSimplicialComplex V}
    (hKL : K ≤ L) :
    PartOrd.of {σ : Finset V // σ ∈ K.faces} ⟶
      PartOrd.of {σ : Finset V // σ ∈ L.faces} :=
  PartOrd.ofHom
    { toFun := fun σ => ⟨σ.1, hKL σ.2⟩
      monotone' := fun _ _ h => h }

/-- The barycentric realization map `Φ` is natural under inclusions `K ≤ L`
of pre-abstract simplicial complexes. -/
theorem faceNerveRealizationToGeometric_naturality {V : Type u}
    {K L : PreAbstractSimplicialComplex V} (hKL : K ≤ L) :
    SSet.toTop.map (PartOrd.nerveFunctor.map (facePosetHomOfLE hKL)) ≫
        faceNerveRealizationToGeometric L =
      faceNerveRealizationToGeometric K ≫ simplicialComplexGeometricMap hKL := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left, sSetTopAdj.homEquiv_naturality_right]
  unfold faceNerveRealizationToGeometric
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  ext Δ s
  change ((faceNerveToSingularGeometric L).app Δ)
      ((PartOrd.nerveFunctor.map (facePosetHomOfLE hKL)).app Δ s) =
    (TopCat.toSSet.map (simplicialComplexGeometricMap hKL)).app Δ
      ((faceNerveToSingularGeometric K).app Δ s)
  apply (TopCat.toSSetObjEquiv (simplicialComplexGeometricSpace L) Δ).injective
  ext t
  rfl

/-- Natural transformation from the geometric realization of the Vietoris–Rips
face-poset nerve filtration to the geometric Vietoris–Rips filtration in `TopCat.{u}`. -/
noncomputable def memoryRipsFaceNerveToGeometric
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) :
    memoryRipsFaceNerveFiltration vertices encode ⋙ SSet.toTop ⟶
      memoryRipsGeometricFiltration vertices encode where
  app scale :=
    faceNerveRealizationToGeometric (memoryRipsComplex vertices encode scale)
  naturality _ _ f :=
    faceNerveRealizationToGeometric_naturality
      (memoryRipsComplex_mono vertices encode (leOfHom f))

end BarycentricMap

/-! ## Part 3: Bijectivity, Chamber Cover, & Topological Equivalence -/

section Homeomorphism

/-- Explicit evaluation of `faceNerveRealizationToGeometric K` on a point coming
from an `n`-simplex `s` and barycentric coordinates `t : StdSimplex ℝ (Fin (n + 1))`. -/
theorem faceNerveRealizationToGeometric_eval {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    (faceNerveRealizationToGeometric K
      (SSet.toTop.map (SSet.yonedaEquiv.symm s) (⦋n⦌.toTopHomeo.symm t))).1 =
      faceNerveBarycentricEval K s t := by
  let P := PartOrd.of {σ : Finset V // σ ∈ K.faces}
  let N := PartOrd.nerveFunctor.obj P
  let Y := simplicialComplexGeometricSpace K
  let φ : N ⟶ TopCat.toSSet.obj Y := faceNerveToSingularGeometric K
  have hunit :
      ((sSetTopAdj.unit.app N).app (op ⦋n⦌) s).down =
        SSet.toTopSimplex.inv.app ⦋n⦌ ≫ SSet.toTop.map (SSet.yonedaEquiv.symm s) :=
    sSetTopAdj_unit_app_app_down N (op ⦋n⦌) s
  have hφ :
      ((sSetTopAdj.homEquiv N Y) (faceNerveRealizationToGeometric K)).app (op ⦋n⦌) s =
        φ.app (op ⦋n⦌) s := by
    unfold faceNerveRealizationToGeometric
    rw [Equiv.apply_symm_apply]
  have hdown := congrArg (fun g : (TopCat.toSSet.obj Y).obj (op ⦋n⦌) =>
    TopCat.toSSetObjEquiv Y (op ⦋n⦌) g t) hφ
  have hlhs :
      TopCat.toSSetObjEquiv Y (op ⦋n⦌)
          (((sSetTopAdj.homEquiv N Y) (faceNerveRealizationToGeometric K)).app (op ⦋n⦌) s) t =
        (faceNerveRealizationToGeometric K)
          ((SSet.toTop.map (SSet.yonedaEquiv.symm s))
            ((SSet.toTopSimplex.inv.app ⦋n⦌) ⟨t⟩)) := by
    have hcomp :
        (((sSetTopAdj.homEquiv N Y) (faceNerveRealizationToGeometric K)).app (op ⦋n⦌) s).down =
          ((sSetTopAdj.unit.app N).app (op ⦋n⦌) s).down ≫
            faceNerveRealizationToGeometric K := rfl
    change ConcreteCategory.hom
        ((((sSetTopAdj.homEquiv N Y) (faceNerveRealizationToGeometric K)).app
          (op ⦋n⦌) s).down) ⟨t⟩ = _
    rw [hcomp, hunit]
    rfl
  have hrhs :
      (TopCat.toSSetObjEquiv Y (op ⦋n⦌) (φ.app (op ⦋n⦌) s) t).1 =
        faceNerveBarycentricEval K s t := by
    change (⟨faceNerveBarycentricEval K s t, _⟩ : Y).1 = _
    rfl
  have hsymm : ⦋n⦌.toTopHomeo.symm t = (SSet.toTopSimplex.inv.app ⦋n⦌) ⟨t⟩ := rfl
  rw [hsymm, ← hlhs, hdown]
  exact hrhs

private noncomputable def nerveNonDegenerateTail {P : Type u} [PartialOrder P]
    {n : ℕ} (x : (nerve P).N) (hdim : x.dim = n + 1) : (nerve P).N :=
  let ι : ⦋n⦌ ⟶ ⦋x.dim⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun i => ⟨i.1 + 1, show i.1 + 1 < x.dim + 1 from by
          have hi : i.1 < n + 1 := i.isLt
          omega⟩,
        fun _ _ hij => Nat.succ_le_succ hij⟩
  let s' : (nerve P).obj (op ⦋n⦌) := (nerve P).map ι.op x.simplex
  SSet.N.mk s' (by
    rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
    have hx : StrictMono x.simplex.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x.simplex).mp x.nonDegenerate
    intro i j hij
    exact hx (Fin.mk_lt_mk.mpr (Nat.succ_lt_succ hij)))

private lemma stdSimplex_tail_exists {n : ℕ}
    (t : Convexity.StdSimplex ℝ (Fin (n + 2))) (ht : ∀ i, 0 < t.weights i) :
    ∃ (t' : Convexity.StdSimplex ℝ (Fin (n + 1))),
      (∀ i, 0 < t'.weights i) ∧
      t.weights 0 < 1 ∧
      ∀ i : Fin (n + 1), t'.weights i = (1 - t.weights 0)⁻¹ * t.weights i.succ := by
  have hsum_succ : t.weights 0 + ∑ i : Fin (n + 1), t.weights i.succ = 1 := by
    rw [← Fin.sum_univ_succ]
    exact t.total_of_fintype
  have hpos_rest : 0 < ∑ i : Fin (n + 1), t.weights i.succ :=
    Finset.sum_pos (fun i _ => ht i.succ) Finset.univ_nonempty
  have ht0_lt : t.weights 0 < 1 := by linarith
  have h1mt0 : 0 < 1 - t.weights 0 := sub_pos.mpr ht0_lt
  have hsum_eq : ∑ i : Fin (n + 1), t.weights i.succ = 1 - t.weights 0 := by linarith
  let t' : Convexity.StdSimplex ℝ (Fin (n + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i => (1 - t.weights 0)⁻¹ * t.weights i.succ)
      nonneg := fun i => mul_nonneg (inv_nonneg.mpr h1mt0.le) (t.nonneg i.succ)
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ i : Fin (n + 1), (1 - t.weights 0)⁻¹ * t.weights i.succ = 1
        rw [← Finset.mul_sum, hsum_eq]
        exact inv_mul_cancel₀ h1mt0.ne' }
  refine ⟨t', ?_, ht0_lt, ?_⟩
  · intro i
    exact mul_pos (inv_pos.mpr h1mt0) (ht i.succ)
  · intro i
    rfl

private lemma subBarycenter_apply_mem {V : Type u} (σ : Finset V) (hσ : σ.Nonempty)
    {v : V} (hv : v ∈ σ) :
    (Convexity.StdSimplex.subBarycenter (K := ℝ) σ hσ).weights v = (σ.card : ℝ)⁻¹ := by
  classical
  simp only [Convexity.StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single v
    (fun a _ ha => by simp [ha])
    (fun hnot => (hnot hv).elim)]
  simp

private lemma subBarycenter_apply_pos {V : Type u} (σ : Finset V) (hσ : σ.Nonempty)
    {v : V} (hv : v ∈ σ) :
    0 < (Convexity.StdSimplex.subBarycenter (K := ℝ) σ hσ).weights v := by
  rw [subBarycenter_apply_mem σ hσ hv]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hσ))

private theorem barycentricEval_support_eq_last {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) (ht : ∀ i, 0 < t.weights i) :
    (faceNerveBarycentricEval K s t).weights.support = ((nerveAt s).obj (Fin.last n)).1 := by
  apply Finset.Subset.antisymm (faceNerveBarycentricEval_support_subset_last K s t)
  intro v hv
  rw [Finsupp.mem_support_iff, faceNerveBarycentricEval_weights_apply]
  refine ne_of_gt (Finset.sum_pos'
    (fun i _ => mul_nonneg (t.nonneg i) (Convexity.StdSimplex.weights_nonneg _))
    ⟨Fin.last n, Finset.mem_univ _, mul_pos (ht _) (subBarycenter_apply_pos _ _ hv)⟩)

private theorem barycentricEval_mem_first_iff {V : Type u}
    (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (s : (nerve {σ : Finset V // σ ∈ K.faces}).obj (op ⦋n⦌))
    (t : Convexity.StdSimplex ℝ (Fin (n + 1))) (ht : ∀ i, 0 < t.weights i) (v : V) :
    v ∈ ((nerveAt s).obj 0).1 ↔
      ∀ u : V, (faceNerveBarycentricEval K s t).weights u ≤
        (faceNerveBarycentricEval K s t).weights v := by
  constructor
  · intro hv u
    rw [faceNerveBarycentricEval_weights_apply, faceNerveBarycentricEval_weights_apply]
    refine Finset.sum_le_sum fun i _ => ?_
    have hvi : v ∈ ((nerveAt s).obj i).1 := (nerveAt s).monotone (Fin.zero_le i) hv
    rw [subBarycenter_apply_mem _ _ hvi]
    refine mul_le_mul_of_nonneg_left ?_ (t.nonneg i)
    by_cases hui : u ∈ ((nerveAt s).obj i).1
    · rw [subBarycenter_apply_mem _ _ hui]
    · rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hui]
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · intro hmax
    by_contra hvnot
    obtain ⟨u₀, hu₀⟩ := mem_faces_nonempty ((nerveAt s).obj 0).2
    have hle := hmax u₀
    rw [faceNerveBarycentricEval_weights_apply, faceNerveBarycentricEval_weights_apply] at hle
    have hlt :
        (∑ i : Fin (n + 1), t.weights i *
          (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt s).obj i).1
            (mem_faces_nonempty ((nerveAt s).obj i).2)).weights v) <
        ∑ i : Fin (n + 1), t.weights i *
          (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt s).obj i).1
            (mem_faces_nonempty ((nerveAt s).obj i).2)).weights u₀ := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
      · have hu₀i : u₀ ∈ ((nerveAt s).obj i).1 := (nerveAt s).monotone (Fin.zero_le i) hu₀
        rw [subBarycenter_apply_mem _ _ hu₀i]
        refine mul_le_mul_of_nonneg_left ?_ (t.nonneg i)
        by_cases hvi : v ∈ ((nerveAt s).obj i).1
        · rw [subBarycenter_apply_mem _ _ hvi]
        · rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hvi]
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
      · rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hvnot, mul_zero]
        exact mul_pos (ht 0) (subBarycenter_apply_pos _ _ hu₀)
    exact (not_le_of_gt hlt) hle

private theorem barycentricEval_unique_representation {V : Type u}
    (K : PreAbstractSimplicialComplex V) :
    ∀ (m n : ℕ)
      (x : (nerve {σ : Finset V // σ ∈ K.faces}).N)
      (y : (nerve {σ : Finset V // σ ∈ K.faces}).N),
      x.dim = m → y.dim = n →
      ∀ (t : Convexity.StdSimplex ℝ (Fin (x.dim + 1)))
        (s : Convexity.StdSimplex ℝ (Fin (y.dim + 1))),
        (∀ i, 0 < t.weights i) → (∀ j, 0 < s.weights j) →
      faceNerveBarycentricEval K x.simplex t = faceNerveBarycentricEval K y.simplex s →
      x = y ∧ HEq t s := by
  classical
  intro m
  induction m with
  | zero =>
    intro n x y hxdim hydim t s ht hs heq
    have hy_strict : StrictMono y.simplex.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono y.simplex).mp y.nonDegenerate
    have hsup_eq :
        (faceNerveBarycentricEval K x.simplex t).weights.support =
          (faceNerveBarycentricEval K y.simplex s).weights.support :=
      congrArg (fun w : Convexity.StdSimplex ℝ V => w.weights.support) heq
    rw [barycentricEval_support_eq_last K x.simplex t ht,
      barycentricEval_support_eq_last K y.simplex s hs] at hsup_eq
    have h0_eq : (nerveAt x.simplex).obj 0 = (nerveAt y.simplex).obj 0 := by
      apply Subtype.ext
      ext v
      rw [barycentricEval_mem_first_iff K x.simplex t ht,
        barycentricEval_mem_first_iff K y.simplex s hs, heq]
    have hlast_eq : (nerveAt x.simplex).obj (Fin.last x.dim) =
        (nerveAt y.simplex).obj (Fin.last y.dim) := Subtype.ext hsup_eq
    have hlast_x : Fin.last x.dim = 0 := Fin.ext (by simp [hxdim])
    rw [hlast_x, h0_eq] at hlast_eq
    have hy0 : (0 : Fin (y.dim + 1)) = Fin.last y.dim := hy_strict.injective hlast_eq
    have hydim0 : y.dim = 0 := by
      have hv := congrArg Fin.val hy0
      simpa using hv.symm
    have hdim_eq : x.dim = y.dim := hxdim.trans hydim0.symm
    have hxy : x = y := by
      rcases x with ⟨⟨dx, sx⟩, hsx⟩
      rcases y with ⟨⟨dy, sy⟩, hsy⟩
      dsimp at hxdim hydim0 hdim_eq h0_eq
      subst hdim_eq
      subst hxdim
      congr 1
      congr 1
      apply ComposableArrows.ext
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i
        have : Subsingleton (Fin ((unop (op ⦋0⦌)).len + 1)) :=
          inferInstanceAs (Subsingleton (Fin 1))
        have hi0 : i = 0 := Subsingleton.elim i 0
        rw [hi0]
        exact h0_eq
    refine ⟨hxy, ?_⟩
    subst hxy
    have hsub : Subsingleton (Fin (x.dim + 1)) := by
      rw [hxdim]
      exact Fin.subsingleton_one
    exact heq_of_eq (Subsingleton.elim t s)
  | succ m ih =>
    intro n x y hxdim hydim t s ht hs heq
    have hx_strict : StrictMono x.simplex.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x.simplex).mp x.nonDegenerate
    have hy_strict : StrictMono y.simplex.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono y.simplex).mp y.nonDegenerate
    have hsup_eq :
        (faceNerveBarycentricEval K x.simplex t).weights.support =
          (faceNerveBarycentricEval K y.simplex s).weights.support :=
      congrArg (fun w : Convexity.StdSimplex ℝ V => w.weights.support) heq
    rw [barycentricEval_support_eq_last K x.simplex t ht,
      barycentricEval_support_eq_last K y.simplex s hs] at hsup_eq
    have h0_eq : (nerveAt x.simplex).obj 0 = (nerveAt y.simplex).obj 0 := by
      apply Subtype.ext
      ext v
      rw [barycentricEval_mem_first_iff K x.simplex t ht,
        barycentricEval_mem_first_iff K y.simplex s hs, heq]
    have hlast_eq : (nerveAt x.simplex).obj (Fin.last x.dim) =
        (nerveAt y.simplex).obj (Fin.last y.dim) := Subtype.ext hsup_eq
    have hy_pos : 0 < y.dim := by
      by_contra hy0
      have hyz : y.dim = 0 := Nat.eq_zero_of_not_pos hy0
      have hlast_y : Fin.last y.dim = 0 := Fin.ext (by simp [hyz])
      have h0_lt : (0 : Fin (x.dim + 1)) < Fin.last x.dim := by
        change (0 : Fin (x.dim + 1)).val < (Fin.last x.dim).val
        rw [Fin.val_zero, Fin.val_last]
        omega
      have hne : (nerveAt x.simplex).obj 0 ≠ (nerveAt x.simplex).obj (Fin.last x.dim) :=
        (hx_strict h0_lt).ne
      apply hne
      calc
        (nerveAt x.simplex).obj 0 = (nerveAt y.simplex).obj 0 := h0_eq
        _ = (nerveAt y.simplex).obj (Fin.last y.dim) := by rw [hlast_y]
        _ = (nerveAt x.simplex).obj (Fin.last x.dim) := hlast_eq.symm
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hy_pos.ne'
    let x' := nerveNonDegenerateTail x hxdim
    let y' := nerveNonDegenerateTail y hn'
    let t_cast : Convexity.StdSimplex ℝ (Fin (m + 2)) :=
      { weights := Finsupp.equivFunOnFinite.symm
          (fun i => t.weights (Fin.cast (by rw [hxdim]) i))
        nonneg := fun i => t.nonneg _
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          change ∑ i : Fin (m + 2), t.weights (Fin.cast (by rw [hxdim]) i) = 1
          have h := t.total_of_fintype
          rw [← h]
          exact Fintype.sum_equiv (Fin.castOrderIso (by rw [hxdim])).toEquiv _ _ (fun _ => rfl) }
    let s_cast : Convexity.StdSimplex ℝ (Fin (n' + 2)) :=
      { weights := Finsupp.equivFunOnFinite.symm
          (fun j => s.weights (Fin.cast (by rw [hn']) j))
        nonneg := fun j => s.nonneg _
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          change ∑ j : Fin (n' + 2), s.weights (Fin.cast (by rw [hn']) j) = 1
          have h := s.total_of_fintype
          rw [← h]
          exact Fintype.sum_equiv (Fin.castOrderIso (by rw [hn'])).toEquiv _ _ (fun _ => rfl) }
    have ht_cast_pos : ∀ i, 0 < t_cast.weights i := fun i => ht _
    have hs_cast_pos : ∀ j, 0 < s_cast.weights j := fun j => hs _
    obtain ⟨t', ht'_pos, ht0_lt, ht'_eq⟩ := stdSimplex_tail_exists t_cast ht_cast_pos
    obtain ⟨s', hs'_pos, hs0_lt, hs'_eq⟩ := stdSimplex_tail_exists s_cast hs_cast_pos
    let x1 : Fin (x.dim + 1) := ⟨1, by omega⟩
    let y1 : Fin (y.dim + 1) := ⟨1, by omega⟩
    have hx01 : x.simplex.obj (⟨0, by omega⟩ : Fin (x.dim + 1)) < x.simplex.obj x1 :=
      hx_strict (Fin.mk_lt_mk.mpr (by omega))
    have hy01 : y.simplex.obj (⟨0, by omega⟩ : Fin (y.dim + 1)) < y.simplex.obj y1 :=
      hy_strict (Fin.mk_lt_mk.mpr (by omega))
    have hx_diff : (((nerveAt x.simplex).obj x1).1 \ ((nerveAt x.simplex).obj 0).1).Nonempty := by
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot
      exact (not_le_of_gt hx01) hnot
    have hy_diff : (((nerveAt y.simplex).obj y1).1 \ ((nerveAt y.simplex).obj 0).1).Nonempty := by
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnot
      exact (not_le_of_gt hy01) hnot
    obtain ⟨u₁, hu₁⟩ := hx_diff
    obtain ⟨v₁, hv₁⟩ := hy_diff
    have hu₁_in : u₁ ∈ ((nerveAt x.simplex).obj x1).1 := (Finset.mem_sdiff.mp hu₁).1
    have hu₁_out : u₁ ∉ ((nerveAt x.simplex).obj 0).1 := (Finset.mem_sdiff.mp hu₁).2
    have hv₁_in : v₁ ∈ ((nerveAt y.simplex).obj y1).1 := (Finset.mem_sdiff.mp hv₁).1
    have hv₁_out : v₁ ∉ ((nerveAt y.simplex).obj 0).1 := (Finset.mem_sdiff.mp hv₁).2
    have hle_u₁ : ∀ u ∉ ((nerveAt x.simplex).obj 0).1,
        (faceNerveBarycentricEval K x.simplex t).weights u ≤
          (faceNerveBarycentricEval K x.simplex t).weights u₁ := by
      intro u hu
      rw [faceNerveBarycentricEval_weights_apply, faceNerveBarycentricEval_weights_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi0 : i = 0
      · subst hi0
        rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hu,
          Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hu₁_out]
      · have hx1i : x1 ≤ i := Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0))
        have hu₁i : u₁ ∈ ((nerveAt x.simplex).obj i).1 := (nerveAt x.simplex).monotone hx1i hu₁_in
        rw [subBarycenter_apply_mem _ _ hu₁i]
        refine mul_le_mul_of_nonneg_left ?_ (t.nonneg i)
        by_cases hui : u ∈ ((nerveAt x.simplex).obj i).1
        · rw [subBarycenter_apply_mem _ _ hui]
        · rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hui]
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
    have hle_v₁ : ∀ v ∉ ((nerveAt y.simplex).obj 0).1,
        (faceNerveBarycentricEval K y.simplex s).weights v ≤
          (faceNerveBarycentricEval K y.simplex s).weights v₁ := by
      intro v hv
      rw [faceNerveBarycentricEval_weights_apply, faceNerveBarycentricEval_weights_apply]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj0 : j = 0
      · subst hj0
        rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hv,
          Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hv₁_out]
      · have hy1j : y1 ≤ j := Fin.mk_le_mk.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0))
        have hv₁j : v₁ ∈ ((nerveAt y.simplex).obj j).1 := (nerveAt y.simplex).monotone hy1j hv₁_in
        rw [subBarycenter_apply_mem _ _ hv₁j]
        refine mul_le_mul_of_nonneg_left ?_ (s.nonneg j)
        by_cases hvj : v ∈ ((nerveAt y.simplex).obj j).1
        · rw [subBarycenter_apply_mem _ _ hvj]
        · rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hvj]
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
    have hM1_eq :
        (faceNerveBarycentricEval K x.simplex t).weights u₁ =
          (faceNerveBarycentricEval K y.simplex s).weights v₁ := by
      have hu₁_not_y : u₁ ∉ ((nerveAt y.simplex).obj 0).1 := by rw [← h0_eq]; exact hu₁_out
      have hv₁_not_x : v₁ ∉ ((nerveAt x.simplex).obj 0).1 := by rw [h0_eq]; exact hv₁_out
      apply le_antisymm
      · rw [heq]
        exact hle_v₁ u₁ hu₁_not_y
      · rw [← heq]
        exact hle_u₁ v₁ hv₁_not_x
    obtain ⟨u₀, hu₀⟩ := mem_faces_nonempty ((nerveAt x.simplex).obj 0).2
    have hu₀y : u₀ ∈ ((nerveAt y.simplex).obj 0).1 := by rw [← h0_eq]; exact hu₀
    have hM0_eq :
        (faceNerveBarycentricEval K x.simplex t).weights u₀ =
          (faceNerveBarycentricEval K y.simplex s).weights u₀ := by
      rw [heq]
    have hdiff_x :
        (faceNerveBarycentricEval K x.simplex t).weights u₀ -
          (faceNerveBarycentricEval K x.simplex t).weights u₁ =
          t.weights 0 * (((nerveAt x.simplex).obj 0).1.card : ℝ)⁻¹ := by
      rw [faceNerveBarycentricEval_weights_apply, faceNerveBarycentricEval_weights_apply,
        ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      have h0_term :
          t.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj 0).1
            (mem_faces_nonempty ((nerveAt x.simplex).obj 0).2)).weights u₀ -
          t.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj 0).1
            (mem_faces_nonempty ((nerveAt x.simplex).obj 0).2)).weights u₁ =
          t.weights 0 * (((nerveAt x.simplex).obj 0).1.card : ℝ)⁻¹ := by
        rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hu₁_out, mul_zero,
          sub_zero, subBarycenter_apply_mem _ _ hu₀]
      have htail_zero :
          ∑ i : Fin x.dim,
            (t.weights i.succ * (Convexity.StdSimplex.subBarycenter (K := ℝ)
              ((nerveAt x.simplex).obj i.succ).1
              (mem_faces_nonempty ((nerveAt x.simplex).obj i.succ).2)).weights u₀ -
            t.weights i.succ * (Convexity.StdSimplex.subBarycenter (K := ℝ)
              ((nerveAt x.simplex).obj i.succ).1
              (mem_faces_nonempty ((nerveAt x.simplex).obj i.succ).2)).weights u₁) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi1 : x1 ≤ i.succ := Fin.mk_le_mk.mpr (Nat.succ_pos i.1)
        have hu₀i : u₀ ∈ ((nerveAt x.simplex).obj i.succ).1 :=
          (nerveAt x.simplex).monotone (Fin.zero_le _) hu₀
        have hu₁i : u₁ ∈ ((nerveAt x.simplex).obj i.succ).1 :=
          (nerveAt x.simplex).monotone hi1 hu₁_in
        rw [subBarycenter_apply_mem _ _ hu₀i, subBarycenter_apply_mem _ _ hu₁i, sub_self]
      rw [h0_term, htail_zero, add_zero]
    have hdiff_y :
        (faceNerveBarycentricEval K y.simplex s).weights u₀ -
          (faceNerveBarycentricEval K y.simplex s).weights v₁ =
          s.weights 0 * (((nerveAt y.simplex).obj 0).1.card : ℝ)⁻¹ := by
      rw [faceNerveBarycentricEval_weights_apply, faceNerveBarycentricEval_weights_apply,
        ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      have h0_term :
          s.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj 0).1
            (mem_faces_nonempty ((nerveAt y.simplex).obj 0).2)).weights u₀ -
          s.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj 0).1
            (mem_faces_nonempty ((nerveAt y.simplex).obj 0).2)).weights v₁ =
          s.weights 0 * (((nerveAt y.simplex).obj 0).1.card : ℝ)⁻¹ := by
        rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hv₁_out, mul_zero,
          sub_zero, subBarycenter_apply_mem _ _ hu₀y]
      have htail_zero :
          ∑ j : Fin y.dim,
            (s.weights j.succ * (Convexity.StdSimplex.subBarycenter (K := ℝ)
              ((nerveAt y.simplex).obj j.succ).1
              (mem_faces_nonempty ((nerveAt y.simplex).obj j.succ).2)).weights u₀ -
            s.weights j.succ * (Convexity.StdSimplex.subBarycenter (K := ℝ)
              ((nerveAt y.simplex).obj j.succ).1
              (mem_faces_nonempty ((nerveAt y.simplex).obj j.succ).2)).weights v₁) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj1 : y1 ≤ j.succ := Fin.mk_le_mk.mpr (Nat.succ_pos j.1)
        have hu₀j : u₀ ∈ ((nerveAt y.simplex).obj j.succ).1 :=
          (nerveAt y.simplex).monotone (Fin.zero_le _) hu₀y
        have hv₁j : v₁ ∈ ((nerveAt y.simplex).obj j.succ).1 :=
          (nerveAt y.simplex).monotone hj1 hv₁_in
        rw [subBarycenter_apply_mem _ _ hu₀j, subBarycenter_apply_mem _ _ hv₁j, sub_self]
      rw [h0_term, htail_zero, add_zero]
    have ht0_eq_s0 : t.weights 0 = s.weights 0 := by
      have hprod :
          t.weights 0 * (((nerveAt x.simplex).obj 0).1.card : ℝ)⁻¹ =
            s.weights 0 * (((nerveAt y.simplex).obj 0).1.card : ℝ)⁻¹ := by
        rw [← hdiff_x, ← hdiff_y, hM0_eq, hM1_eq]
      have hcard_eq : (((nerveAt x.simplex).obj 0).1.card : ℝ)⁻¹ =
          (((nerveAt y.simplex).obj 0).1.card : ℝ)⁻¹ := by
        rw [h0_eq]
      have hne : (((nerveAt y.simplex).obj 0).1.card : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr
          (Finset.card_ne_zero.mpr (mem_faces_nonempty ((nerveAt y.simplex).obj 0).2)))
      rw [hcard_eq] at hprod
      exact mul_right_cancel₀ hne hprod
    have htc0_eq_sc0 : t_cast.weights 0 = s_cast.weights 0 := by
      change t.weights (Fin.cast (by rw [hxdim]) 0) = s.weights (Fin.cast (by rw [hn']) 0)
      simpa using ht0_eq_s0
    have hx'_obj : ∀ (i : Fin (m + 1)),
        ((nerveAt x'.simplex).obj i) = (nerveAt x.simplex).obj ⟨i.1 + 1, by omega⟩ :=
      fun _ => rfl
    have hy'_obj : ∀ (j : Fin (n' + 1)),
        ((nerveAt y'.simplex).obj j) = (nerveAt y.simplex).obj ⟨j.1 + 1, by omega⟩ :=
      fun _ => rfl
    have hdecomp_x : ∀ v : V,
        (faceNerveBarycentricEval K x.simplex t).weights v =
          t_cast.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj 0).1
            (mem_faces_nonempty ((nerveAt x.simplex).obj 0).2)).weights v +
          (1 - t_cast.weights 0) * (faceNerveBarycentricEval K x'.simplex t').weights v := by
      intro v
      have hx1 : m + 2 = x.dim + 1 := by rw [hxdim]
      have hleft_eq :
          (∑ i : Fin (x.dim + 1), t.weights i *
            (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj i).1
              (mem_faces_nonempty ((nerveAt x.simplex).obj i).2)).weights v) =
          ∑ i : Fin (m + 2), t_cast.weights i *
            (Convexity.StdSimplex.subBarycenter (K := ℝ)
              (((nerveAt x.simplex).obj (Fin.cast hx1 i)).1)
              (mem_faces_nonempty
                ((nerveAt x.simplex).obj (Fin.cast hx1 i)).2)).weights v := by
        exact (Fintype.sum_equiv (Fin.castOrderIso hx1).toEquiv _ _
          (fun _ => rfl)).symm
      calc
        (faceNerveBarycentricEval K x.simplex t).weights v
            = ∑ i : Fin (x.dim + 1), t.weights i *
                (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj i).1
                  (mem_faces_nonempty ((nerveAt x.simplex).obj i).2)).weights v :=
              faceNerveBarycentricEval_weights_apply K x.simplex t v
        _ = ∑ i : Fin (m + 2), t_cast.weights i *
              (Convexity.StdSimplex.subBarycenter (K := ℝ)
                (((nerveAt x.simplex).obj (Fin.cast hx1 i)).1)
                (mem_faces_nonempty
                  ((nerveAt x.simplex).obj (Fin.cast hx1 i)).2)).weights v :=
              hleft_eq
        _ = t_cast.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj 0).1
                (mem_faces_nonempty ((nerveAt x.simplex).obj 0).2)).weights v +
              (1 - t_cast.weights 0) *
                (∑ i : Fin (m + 1), t'.weights i *
                  (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x'.simplex).obj i).1
                    (mem_faces_nonempty ((nerveAt x'.simplex).obj i).2)).weights v) := by
              rw [Fin.sum_univ_succ]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_assoc, ht'_eq i, mul_inv_cancel_left₀ (sub_ne_zero.mpr ht0_lt.ne')]
              congr 1
        _ = t_cast.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt x.simplex).obj 0).1
                (mem_faces_nonempty ((nerveAt x.simplex).obj 0).2)).weights v +
              (1 - t_cast.weights 0) * (faceNerveBarycentricEval K x'.simplex t').weights v := by
              congr 2
              exact (faceNerveBarycentricEval_weights_apply K x'.simplex t' v).symm
    have hdecomp_y : ∀ v : V,
        (faceNerveBarycentricEval K y.simplex s).weights v =
          s_cast.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj 0).1
            (mem_faces_nonempty ((nerveAt y.simplex).obj 0).2)).weights v +
          (1 - s_cast.weights 0) * (faceNerveBarycentricEval K y'.simplex s').weights v := by
      intro v
      have hy1 : n' + 2 = y.dim + 1 := by rw [hn']
      have hleft_eq :
          (∑ j : Fin (y.dim + 1), s.weights j *
            (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj j).1
              (mem_faces_nonempty ((nerveAt y.simplex).obj j).2)).weights v) =
          ∑ j : Fin (n' + 2), s_cast.weights j *
            (Convexity.StdSimplex.subBarycenter (K := ℝ)
              (((nerveAt y.simplex).obj (Fin.cast hy1 j)).1)
              (mem_faces_nonempty
                ((nerveAt y.simplex).obj (Fin.cast hy1 j)).2)).weights v := by
        exact (Fintype.sum_equiv (Fin.castOrderIso hy1).toEquiv _ _
          (fun _ => rfl)).symm
      calc
        (faceNerveBarycentricEval K y.simplex s).weights v
            = ∑ j : Fin (y.dim + 1), s.weights j *
                (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj j).1
                  (mem_faces_nonempty ((nerveAt y.simplex).obj j).2)).weights v :=
              faceNerveBarycentricEval_weights_apply K y.simplex s v
        _ = ∑ j : Fin (n' + 2), s_cast.weights j *
              (Convexity.StdSimplex.subBarycenter (K := ℝ)
                (((nerveAt y.simplex).obj (Fin.cast hy1 j)).1)
                (mem_faces_nonempty
                  ((nerveAt y.simplex).obj (Fin.cast hy1 j)).2)).weights v :=
              hleft_eq
        _ = s_cast.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj 0).1
                (mem_faces_nonempty ((nerveAt y.simplex).obj 0).2)).weights v +
              (1 - s_cast.weights 0) *
                (∑ j : Fin (n' + 1), s'.weights j *
                  (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y'.simplex).obj j).1
                    (mem_faces_nonempty ((nerveAt y'.simplex).obj j).2)).weights v) := by
              rw [Fin.sum_univ_succ]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← mul_assoc, hs'_eq j, mul_inv_cancel_left₀ (sub_ne_zero.mpr hs0_lt.ne')]
              congr 1
        _ = s_cast.weights 0 * (Convexity.StdSimplex.subBarycenter (K := ℝ) ((nerveAt y.simplex).obj 0).1
                (mem_faces_nonempty ((nerveAt y.simplex).obj 0).2)).weights v +
              (1 - s_cast.weights 0) * (faceNerveBarycentricEval K y'.simplex s').weights v := by
              congr 2
              exact (faceNerveBarycentricEval_weights_apply K y'.simplex s' v).symm
    have heq_tail : faceNerveBarycentricEval K x'.simplex t' =
        faceNerveBarycentricEval K y'.simplex s' := by
      ext v
      have hweq := congrArg (fun w : Convexity.StdSimplex ℝ V => w.weights v) heq
      rw [hdecomp_x v, hdecomp_y v, htc0_eq_sc0, h0_eq] at hweq
      have hmul : (1 - s_cast.weights 0) * (faceNerveBarycentricEval K x'.simplex t').weights v =
          (1 - s_cast.weights 0) * (faceNerveBarycentricEval K y'.simplex s').weights v :=
        add_left_cancel hweq
      exact mul_left_cancel₀ (sub_ne_zero.mpr hs0_lt.ne') hmul
    obtain ⟨hx'y', ht's'⟩ := ih n' x' y' rfl rfl t' s' ht'_pos hs'_pos heq_tail
    have hm_eq_n' : m = n' := congrArg (fun z => z.dim) hx'y'
    have hdim_eq : x.dim = y.dim := by rw [hxdim, hn', hm_eq_n']
    have hxy : x = y := by
      rcases x with ⟨⟨dx, sx⟩, hsx⟩
      rcases y with ⟨⟨dy, sy⟩, hsy⟩
      dsimp at hxdim hn' hm_eq_n' hdim_eq h0_eq
      subst hdim_eq
      congr 1
      congr 1
      apply ComposableArrows.ext
      · intro i hi
        exact Subsingleton.elim _ _
      · intro i
        by_cases hi0 : i.1 = 0
        · have hi : i = 0 := Fin.ext hi0
          rw [hi]
          exact h0_eq
        · obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne hi0)
          rw [hj]
          have hj_bound : j.1 < m + 1 := Nat.lt_of_lt_of_eq j.isLt hxdim
          have hobj_fn : ∀ (z₁ z₂ : (nerve {σ : Finset V // σ ∈ K.faces}).N)
              (hz : z₁ = z₂) (k : ℕ) (hk₁ : k < z₁.dim + 1) (hk₂ : k < z₂.dim + 1),
              (nerveAt z₁.simplex).obj ⟨k, hk₁⟩ =
                (nerveAt z₂.simplex).obj ⟨k, hk₂⟩ := by
            intro z₁ z₂ hz k hk₁ hk₂
            subst hz
            rfl
          have hobj := hobj_fn x' y' hx'y' j.1 hj_bound
            (Nat.lt_of_lt_of_eq hj_bound (congrArg (· + 1) hm_eq_n'))
          have hdx : (nerveAt x'.simplex).obj ⟨j.1, hj_bound⟩ = dx j.succ :=
            congrArg dx (Fin.ext rfl)
          have hdy :
              (nerveAt y'.simplex).obj ⟨j.1,
                  Nat.lt_of_lt_of_eq hj_bound (congrArg (· + 1) hm_eq_n')⟩ =
                dy j.succ :=
            congrArg dy (Fin.ext rfl)
          exact hdx.symm.trans (hobj.trans hdy)
    refine ⟨hxy, ?_⟩
    subst hxy
    apply heq_of_eq
    ext i
    by_cases hi0 : i.1 = 0
    · have hi : i = 0 := Fin.ext hi0
      rw [hi]
      exact ht0_eq_s0
    · obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_of_val_ne hi0)
      rw [hj]
      have hj_bound : j.1 < m + 1 := Nat.lt_of_lt_of_eq j.isLt hxdim
      let j' : Fin (m + 1) := ⟨j.1, hj_bound⟩
      have hts_eval : ∀ (k : ℕ) (hk : m = k) (w : Convexity.StdSimplex ℝ (Fin (k + 1))),
          HEq t' w → t'.weights j' = w.weights (Fin.cast (by rw [hk]) j') := by
        intro k hk w hw
        subst hk
        exact congrArg (fun u : Convexity.StdSimplex ℝ (Fin (m + 1)) => u.weights j')
          (eq_of_heq hw)
      have hj' := hts_eval n' hm_eq_n' s' ht's'
      have ht_val : t'.weights j' =
          (1 - t_cast.weights 0)⁻¹ * t_cast.weights j'.succ := ht'_eq j'
      have hs_val : s'.weights (Fin.cast (by rw [hm_eq_n']) j') =
          (1 - s_cast.weights 0)⁻¹ *
            s_cast.weights (Fin.cast (by rw [hm_eq_n']) j').succ :=
        hs'_eq (Fin.cast (by rw [hm_eq_n']) j')
      rw [ht_val, hs_val, htc0_eq_sc0] at hj'
      have hne : (1 - s_cast.weights 0)⁻¹ ≠ 0 :=
        inv_ne_zero (sub_ne_zero.mpr hs0_lt.ne')
      have hres := mul_left_cancel₀ hne hj'
      have ht_cast_eq : t_cast.weights j'.succ = t.weights j.succ :=
        congrArg t.weights (Fin.ext rfl)
      have hs_cast_eq : s_cast.weights (Fin.cast (by rw [hm_eq_n']) j').succ =
          s.weights j.succ :=
        congrArg s.weights (Fin.ext rfl)
      exact ht_cast_eq.symm.trans (hres.trans hs_cast_eq)

/-- Every point of `|nerve (facePoset K)|` is represented by a nondegenerate
simplex `x` and strictly positive barycentric coordinates `t`. -/
private theorem exists_nondegenerate_pos_weights {V : Type u}
    (K : PreAbstractSimplicialComplex V)
    (p : |(PartOrd.nerveFunctor.obj (PartOrd.of {σ : Finset V // σ ∈ K.faces}))|) :
    ∃ (x : (nerve {σ : Finset V // σ ∈ K.faces}).N)
      (t : Convexity.StdSimplex ℝ (Fin (x.dim + 1))),
      (∀ i, 0 < t.weights i) ∧
      p = SSet.toTop.map (SSet.yonedaEquiv.symm x.simplex) (⦋x.dim⦌.toTopHomeo.symm t) := by
  classical
  let X : SSet.{u} := nerve {σ : Finset V // σ ∈ K.faces}
  let hc := isColimitOfPreserves (SSet.toTop ⋙ forget (C := TopCat.{u})) (SSet.isColimitCoconeN' X)
  obtain ⟨x₀, q₀, rfl⟩ := Types.jointly_surjective_of_isColimit hc p
  let t₀ : Convexity.StdSimplex ℝ (Fin (x₀.dim + 1)) := ⦋x₀.dim⦌.toTopHomeo q₀
  have hq₀ : q₀ = ⦋x₀.dim⦌.toTopHomeo.symm t₀ := (⦋x₀.dim⦌.toTopHomeo.symm_apply_apply q₀).symm
  let S : Finset (Fin (x₀.dim + 1)) := t₀.weights.support
  have hS_ne : S.Nonempty := Convexity.StdSimplex.support_weights_nonempty t₀
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hS_ne)
  let e : Fin (m + 1) ≃o S := S.orderIsoOfFin hm
  let ι : ⦋m⦌ ⟶ ⦋x₀.dim⦌ :=
    SimplexCategory.Hom.mk ⟨fun i => (e i).1, fun i j hij => e.monotone hij⟩
  let t : Convexity.StdSimplex ℝ (Fin (m + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i => t₀.weights (e i).1)
      nonneg := fun i => t₀.nonneg _
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        change ∑ i : Fin (m + 1), t₀.weights (e i).1 = 1
        calc
          ∑ i : Fin (m + 1), t₀.weights (e i).1
            = ∑ a : S, t₀.weights a.1 := Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)
          _ = ∑ a ∈ S, t₀.weights a := Finset.sum_coe_sort S t₀.weights
          _ = 1 := by simpa [S, Finsupp.sum] using t₀.total }
  have ht_pos : ∀ i, 0 < t.weights i := fun i => by
    change 0 < t₀.weights (e i).1
    exact lt_of_le_of_ne (t₀.nonneg _) (Ne.symm (Finsupp.mem_support_iff.mp (e i).2))
  have ht₀_map : Convexity.StdSimplex.map ι t = t₀ := by
    ext j
    simp only [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases hj : j ∈ S
    · let i₀ := e.symm ⟨j, hj⟩
      have hi₀_eq : ι i₀ = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀_eq, t, i₀]
      · intro i _ hii₀
        have hne : ι i ≠ j := by
          intro heq
          apply hii₀
          have heq' : (e i).1 = (e i₀).1 := heq.trans hi₀_eq.symm
          exact e.injective (Subtype.ext heq')
        simp [hne]
      · intro hi₀
        exact (hi₀ (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact (Finsupp.notMem_support_iff.mp hj).symm
      · intro i _
        have hne : ι i ≠ j := by
          intro heq
          have heq' : (e i).1 = j := heq
          exact hj (heq' ▸ (e i).2)
        simp [hne]
  let y_simplex : X.obj (op ⦋m⦌) := X.map ι.op x₀.simplex
  have hy_nd : y_simplex ∈ X.nonDegenerate m := by
    rw [PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
    have hx₀ : StrictMono x₀.simplex.obj :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono x₀.simplex).mp x₀.nonDegenerate
    intro i j hij
    exact hx₀ (e.strictMono hij)
  let y : X.N := SSet.N.mk y_simplex hy_nd
  have hy_eq : SSet.stdSimplex.map ι ≫ SSet.yonedaEquiv.symm x₀.simplex =
      SSet.yonedaEquiv.symm y.simplex := by
    rw [SSet.yonedaEquiv_symm_naturality_left]
    rfl
  refine ⟨y, t, ht_pos, ?_⟩
  rw [hq₀, ← ht₀_map, SimplexCategory.toTopHomeo_symm_naturality_apply ι t]
  change SSet.toTop.map (SSet.yonedaEquiv.symm x₀.simplex)
      (SSet.toTop.map (SSet.stdSimplex.map ι) (⦋m⦌.toTopHomeo.symm t)) =
    SSet.toTop.map (SSet.yonedaEquiv.symm y.simplex) (⦋m⦌.toTopHomeo.symm t)
  rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, hy_eq]
  rfl

/-- Injectivity of the canonical barycentric realization map `Φ`. -/
theorem faceNerveRealizationToGeometric_injective {V : Type u}
    (K : PreAbstractSimplicialComplex V) :
    Function.Injective (faceNerveRealizationToGeometric K) := by
  intro p₁ p₂ hp
  obtain ⟨x, t, ht, rfl⟩ := exists_nondegenerate_pos_weights K p₁
  obtain ⟨y, s, hs, rfl⟩ := exists_nondegenerate_pos_weights K p₂
  have heq : faceNerveBarycentricEval K x.simplex t = faceNerveBarycentricEval K y.simplex s := by
    have hp' := congrArg Subtype.val hp
    have hp1 : (faceNerveRealizationToGeometric K
        (SSet.toTop.map (SSet.yonedaEquiv.symm x.simplex) (⦋x.dim⦌.toTopHomeo.symm t))).1 =
        faceNerveBarycentricEval K x.simplex t :=
      faceNerveRealizationToGeometric_eval K x.simplex t
    have hp2 : (faceNerveRealizationToGeometric K
        (SSet.toTop.map (SSet.yonedaEquiv.symm y.simplex) (⦋y.dim⦌.toTopHomeo.symm s))).1 =
        faceNerveBarycentricEval K y.simplex s :=
      faceNerveRealizationToGeometric_eval K y.simplex s
    exact (hp1.symm.trans hp').trans hp2
  obtain ⟨hxy, hts⟩ := barycentricEval_unique_representation K x.dim y.dim x y rfl rfl t s ht hs heq
  subst hxy
  rw [eq_of_heq hts]

section ChamberCover

private def chamberFaces {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) :=
  Σ k : Fin vertices.card,
    {v : Fin (k.1 + 1) ↪ {x : V // x ∈ vertices} //
      Finset.univ.image (fun i => (v i).1) ∈
        (memoryRipsComplex vertices encode scale).faces}

private instance {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) :
    Finite (chamberFaces vertices encode scale) := by
  unfold chamberFaces
  infer_instance

private def chamberSet {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale) :
    Set (memoryRipsGeometricRealization vertices encode scale) :=
  {w | w.1.weights.support ⊆ Finset.univ.image (fun i => (c.2.1 i).1) ∧
    Antitone (fun i => w.1.weights (c.2.1 i).1)}

private theorem chamberSet_isClosed {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale) :
    IsClosed (chamberSet vertices encode scale c) := by
  classical
  have heq : chamberSet vertices encode scale c =
      (⋂ x : {x : V // x ∉ Finset.univ.image (fun i => (c.2.1 i).1) ∧ x ∈ vertices},
        Set.ofPred (fun w : memoryRipsGeometricRealization vertices encode scale =>
          w.1.weights x.1 = 0)) ∩
      (⋂ i : Fin (c.1.1 + 1), ⋂ j : {j : Fin (c.1.1 + 1) // i ≤ j},
        Set.ofPred (fun w : memoryRipsGeometricRealization vertices encode scale =>
          w.1.weights (c.2.1 j.1).1 ≤ w.1.weights (c.2.1 i).1)) := by
    ext w
    simp only [chamberSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Subtype.forall]
    constructor
    · rintro ⟨hsub, hant⟩
      refine ⟨fun x ⟨hnot, _⟩ => Finsupp.notMem_support_iff.mp (fun hmem => hnot (hsub hmem)),
        fun i j hij => hant hij⟩
    · rintro ⟨hzero, hant⟩
      refine ⟨fun x hx => ?_, fun i j hij => hant i j hij⟩
      by_contra hnot
      have hxvert : x ∈ vertices := w.2.2.1 hx
      exact (Finsupp.mem_support_iff.mp hx) (hzero x ⟨hnot, hxvert⟩)
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun x => isClosed_eq ?_ continuous_const)
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ ?_)
  · exact (Convexity.StdSimplex.continuous_weights_apply ℝ x.1).comp continuous_subtype_val
  · exact (Convexity.StdSimplex.continuous_weights_apply ℝ (c.2.1 j.1).1).comp
      continuous_subtype_val
  · exact (Convexity.StdSimplex.continuous_weights_apply ℝ (c.2.1 i).1).comp
      continuous_subtype_val

private theorem iUnion_chamberSet_eq_univ {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) :
    (⋃ c : chamberFaces vertices encode scale, chamberSet vertices encode scale c) =
      Set.univ := by
  classical
  ext w
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let σ : Finset V := w.1.weights.support
  have hσ_mem : σ ∈ (memoryRipsComplex vertices encode scale).faces := w.2
  have hσ_ne : σ.Nonempty := mem_faces_nonempty hσ_mem
  have hσ_sub : σ ⊆ vertices := hσ_mem.2.1
  have hσ_le : σ.card ≤ vertices.card := Finset.card_le_card hσ_sub
  have hσ_pos : 0 < σ.card := Finset.card_pos.mpr hσ_ne
  let k : Fin vertices.card := ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hσ_pos Nat.one_pos) hσ_le⟩
  have hcard : σ.card = k.1 + 1 := by
    change σ.card = (σ.card - 1) + 1
    omega
  let u : Fin (k.1 + 1) ≃ σ := (σ.equivFinOfCardEq hcard).symm
  let perm := Tuple.sort (fun i : Fin (k.1 + 1) => -w.1.weights (u i).1)
  let v_fun : Fin (k.1 + 1) → {x : V // x ∈ vertices} :=
    fun i => ⟨(u (perm i)).1, hσ_sub (u (perm i)).2⟩
  have hv_inj : Function.Injective v_fun := by
    intro i j hij
    have hu : u (perm i) = u (perm j) :=
      Subtype.ext (congrArg (fun z : {x : V // x ∈ vertices} => z.1) hij)
    exact perm.injective (u.injective hu)
  let v : Fin (k.1 + 1) ↪ {x : V // x ∈ vertices} := ⟨v_fun, hv_inj⟩
  have himage : Finset.univ.image (fun i => (v i).1) = σ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, v, v_fun]
    constructor
    · rintro ⟨i, rfl⟩
      exact (u (perm i)).2
    · intro hx
      refine ⟨perm.symm (u.symm ⟨x, hx⟩), ?_⟩
      simp
  let c : chamberFaces vertices encode scale := ⟨k, v, by rwa [himage]⟩
  refine ⟨c, ?_, ?_⟩
  · rw [himage]
  · intro i j hij
    have hmono := Tuple.monotone_sort (fun i : Fin (k.1 + 1) => -w.1.weights (u i).1) hij
    simp only [Function.comp_apply, neg_le_neg_iff] at hmono
    exact hmono

private noncomputable def chamberNerveSimplex {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale) :
    (nerve {σ : Finset V // σ ∈ (memoryRipsComplex vertices encode scale).faces}).obj
      (op ⦋c.1.1⦌) where
  obj i :=
    ⟨(Finset.univ.filter (fun j : Fin (c.1.1 + 1) => j ≤ i)).image (fun j => (c.2.1 j).1),
      mem_faces_down c.2.2
        (Finset.image_subset_image (Finset.filter_subset _ _))
        ⟨(c.2.1 0).1, Finset.mem_image.mpr
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le i⟩, rfl⟩⟩⟩
  map {_ _} hij :=
    homOfLE (Finset.image_subset_image
      (fun _ hm => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2.trans (leOfHom hij)⟩))
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma chamberNerveSimplex_card {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale) (i : Fin (c.1.1 + 1)) :
    ((chamberNerveSimplex vertices encode scale c).obj i).1.card = i.1 + 1 := by
  classical
  change ((Finset.univ.filter (fun j : Fin (c.1.1 + 1) => j ≤ i)).image
    (fun j => (c.2.1 j).1)).card = i.1 + 1
  rw [Finset.card_image_of_injective _ (fun a b hab => c.2.1.injective (Subtype.ext hab))]
  have hfilt : Finset.univ.filter (fun j : Fin (c.1.1 + 1) => j ≤ i) = Finset.Iic i := by
    ext j
    simp
  rw [hfilt, Fin.card_Iic]

private lemma chamber_telescope_sum {k : ℕ} (f : Fin (k + 1) → ℝ) :
    (∑ i : Fin (k + 1),
      if h : i.1 < k then
        (i.1 + 1 : ℝ) * (f i - f ⟨i.1 + 1, by omega⟩)
      else
        (k + 1 : ℝ) * f i) =
      ∑ i : Fin (k + 1), f i := by
  cases k with
  | zero => simp
  | succ m =>
    let d : Fin (m + 2) → ℝ := fun i =>
      if h : i.1 < m + 1 then f ⟨i.1 + 1, by omega⟩ else 0
    have hsplit : ∀ i : Fin (m + 2),
        (if h : i.1 < m + 1 then
          (i.1 + 1 : ℝ) * (f i - f ⟨i.1 + 1, by omega⟩)
        else
          (↑(m + 1) + 1 : ℝ) * f i) =
        (i.1 + 1 : ℝ) * f i - (i.1 + 1 : ℝ) * d i := by
      intro i
      by_cases hi : i.1 < m + 1
      · simp only [d, hi, ↓reduceDIte]
        ring
      · have hieq : i.1 = m + 1 := by omega
        simp only [d, hieq, lt_self_iff_false, ↓reduceDIte, mul_zero, sub_zero]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have h1 :
        (∑ i : Fin (m + 2), (i.1 + 1 : ℝ) * f i) =
          f 0 + ∑ i : Fin (m + 1), (i.1 + 2 : ℝ) * f i.succ := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Fin.val_succ]
        push_cast
        ring
    have h2 :
        (∑ i : Fin (m + 2), (i.1 + 1 : ℝ) * d i) =
          ∑ i : Fin (m + 1), (i.1 + 1 : ℝ) * f i.succ := by
      rw [Fin.sum_univ_castSucc]
      have hlast : d (Fin.last (m + 1)) = 0 := by
        simp [d]
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : i.1 < m + 1 := i.isLt
      simp only [d, Fin.val_castSucc, hi, ↓reduceDIte]
      rfl
    rw [h1, h2, add_sub_assoc, ← Finset.sum_sub_distrib]
    have hdiff :
        (∑ i : Fin (m + 1), ((i.1 + 2 : ℝ) * f i.succ - (i.1 + 1 : ℝ) * f i.succ)) =
          ∑ i : Fin (m + 1), f i.succ := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff, ← Fin.sum_univ_succ]

private lemma chamber_upper_telescope {k : ℕ} (f : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => j ≤ i),
      if h : i.1 < k then
        f i - f ⟨i.1 + 1, by omega⟩
      else
        f i) =
      f j := by
  have hrec : ∀ d : ℕ, ∀ (a : Fin (k + 1)), a.1 + d = k →
      (∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => a ≤ i),
        if h : i.1 < k then
          f i - f ⟨i.1 + 1, by omega⟩
        else
          f i) = f a := by
    intro d
    induction d with
    | zero =>
      intro a ha
      have ha_last : a = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
      subst ha_last
      have hfilt : Finset.univ.filter (fun i : Fin (k + 1) => Fin.last k ≤ i) = {Fin.last k} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => le_antisymm (Fin.le_last i) h, fun h => h ▸ le_rfl⟩
      rw [hfilt, Finset.sum_singleton, dite_eq_right_iff.mpr (fun h => absurd h (by simp))]
    | succ d ih =>
      intro a ha
      have ha_lt : a.1 < k := by omega
      let a' : Fin (k + 1) := ⟨a.1 + 1, by omega⟩
      have hfilt : Finset.univ.filter (fun i : Fin (k + 1) => a ≤ i) =
          insert a (Finset.univ.filter (fun i : Fin (k + 1) => a' ≤ i)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, a']
        constructor
        · intro hai
          rcases eq_or_lt_of_le hai with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (Fin.mk_le_mk.mpr hlt)
        · rintro (rfl | hai')
          · exact le_rfl
          · exact (Fin.mk_le_mk.mpr (Nat.le_succ _)).trans hai'
      have ha_not : a ∉ Finset.univ.filter (fun i : Fin (k + 1) => a' ≤ i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, a']
        exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      rw [hfilt, Finset.sum_insert ha_not]
      simp only [ha_lt, ↓reduceDIte]
      rw [ih a' (by simp [a']; omega)]
      ring
  exact hrec (k - j.1) j (by omega)

private noncomputable def chamberInverseWeights {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale)
    (w : chamberSet vertices encode scale c) :
    Convexity.StdSimplex ℝ (Fin (c.1.1 + 1)) where
  weights := Finsupp.equivFunOnFinite.symm fun i =>
    if h : i.1 < c.1.1 then
      (i.1 + 1 : ℝ) * (w.1.1.weights (c.2.1 i).1 -
        w.1.1.weights (c.2.1 ⟨i.1 + 1, by omega⟩).1)
    else
      (c.1.1 + 1 : ℝ) * w.1.1.weights (c.2.1 i).1
  nonneg := fun i => by
    change 0 ≤ dite (i.1 < c.1.1) _ _
    split_ifs with h
    · refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
      exact w.2.2 (Fin.mk_le_mk.mpr (Nat.le_succ _))
    · exact mul_nonneg (by positivity) (w.1.1.nonneg _)
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i : Fin (c.1.1 + 1),
      if h : i.1 < c.1.1 then
        (i.1 + 1 : ℝ) * (w.1.1.weights (c.2.1 i).1 -
          w.1.1.weights (c.2.1 ⟨i.1 + 1, by omega⟩).1)
      else
        (c.1.1 + 1 : ℝ) * w.1.1.weights (c.2.1 i).1) = 1
    rw [chamber_telescope_sum (fun i => w.1.1.weights (c.2.1 i).1)]
    have hsup := w.2.1
    rw [← Finset.sum_image (g := fun i => (c.2.1 i).1) (f := fun x => w.1.1.weights x)
      (fun a _ b _ hab => c.2.1.injective (Subtype.ext hab))]
    rw [← Finset.sum_subset hsup (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
    simpa [Finsupp.sum] using w.1.1.total

private theorem chamberInverseWeights_continuous {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale) :
    Continuous (chamberInverseWeights vertices encode scale c) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (c.1.1 + 1))).continuous_iff,
    continuous_pi_iff]
  intro i
  change Continuous (fun w : chamberSet vertices encode scale c =>
    if h : i.1 < c.1.1 then
      (i.1 + 1 : ℝ) * (w.1.1.weights (c.2.1 i).1 -
        w.1.1.weights (c.2.1 ⟨i.1 + 1, by omega⟩).1)
    else
      (c.1.1 + 1 : ℝ) * w.1.1.weights (c.2.1 i).1)
  split_ifs with h
  · refine continuous_const.mul (Continuous.sub ?_ ?_)
    · exact (Convexity.StdSimplex.continuous_weights_apply ℝ (c.2.1 i).1).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    · exact (Convexity.StdSimplex.continuous_weights_apply ℝ
        (c.2.1 ⟨i.1 + 1, by omega⟩).1).comp
        (continuous_subtype_val.comp continuous_subtype_val)
  · refine continuous_const.mul ?_
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ (c.2.1 i).1).comp
      (continuous_subtype_val.comp continuous_subtype_val)

private noncomputable def chamberInverseMap {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale)
    (w : chamberSet vertices encode scale c) :
    |(PartOrd.nerveFunctor.obj
      (PartOrd.of (memoryRipsFacePoset vertices encode scale)))| :=
  SSet.toTop.map (SSet.yonedaEquiv.symm (chamberNerveSimplex vertices encode scale c))
    (⦋c.1.1⦌.toTopHomeo.symm (chamberInverseWeights vertices encode scale c w))

private theorem chamberInverseMap_continuous {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale) :
    Continuous (chamberInverseMap vertices encode scale c) :=
  (SSet.toTop.map _).hom.continuous.comp
    (⦋c.1.1⦌.toTopHomeo.symm.continuous.comp
      (chamberInverseWeights_continuous vertices encode scale c))

private theorem chamberInverseMap_right_inv {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (c : chamberFaces vertices encode scale)
    (w : chamberSet vertices encode scale c) :
    faceNerveRealizationToGeometric (memoryRipsComplex vertices encode scale)
      (chamberInverseMap vertices encode scale c w) = w.1 := by
  classical
  apply Subtype.ext
  unfold chamberInverseMap
  rw [faceNerveRealizationToGeometric_eval]
  ext v
  rw [faceNerveBarycentricEval_weights_apply]
  by_cases hv : v ∈ Finset.univ.image (fun i => (c.2.1 i).1)
  · rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
    have hmem_iff : ∀ i : Fin (c.1.1 + 1),
        (c.2.1 j).1 ∈ ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).1 ↔
          j ≤ i := by
      intro i
      change (c.2.1 j).1 ∈ (Finset.univ.filter (fun a : Fin (c.1.1 + 1) => a ≤ i)).image
        (fun a => (c.2.1 a).1) ↔ j ≤ i
      constructor
      · intro h
        rcases Finset.mem_image.mp h with ⟨a, ha, hab⟩
        have hja : a = j := c.2.1.injective (Subtype.ext hab)
        subst hja
        exact (Finset.mem_filter.mp ha).2
      · intro hji
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, rfl⟩
    have hterm : ∀ i : Fin (c.1.1 + 1),
        (chamberInverseWeights vertices encode scale c w).weights i *
          (Convexity.StdSimplex.subBarycenter (K := ℝ)
            ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).1
            (mem_faces_nonempty
              ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).2)).weights
              (c.2.1 j).1 =
        if j ≤ i then
          if h : i.1 < c.1.1 then
            w.1.1.weights (c.2.1 i).1 - w.1.1.weights (c.2.1 ⟨i.1 + 1, by omega⟩).1
          else
            w.1.1.weights (c.2.1 i).1
        else 0 := by
      intro i
      by_cases hji : j ≤ i
      · simp only [hji, ↓reduceIte]
        have hmem := (hmem_iff i).mpr hji
        have hval :
            (Convexity.StdSimplex.subBarycenter (K := ℝ)
              ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).1
              (mem_faces_nonempty
                ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).2)).weights
                (c.2.1 j).1 =
            ((i.1 + 1 : ℝ))⁻¹ := by
          have hcard :
              ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).1.card =
                i.1 + 1 :=
            chamberNerveSimplex_card vertices encode scale c i
          rw [subBarycenter_apply_mem _ _ hmem, hcard]
          norm_cast
        rw [hval]
        change dite (i.1 < c.1.1) _ _ * ((i.1 + 1 : ℝ))⁻¹ = _
        split_ifs with hlt
        · have hne : (i.1 + 1 : ℝ) ≠ 0 := by positivity
          rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
        · have hlt' : i.1 = c.1.1 := by omega
          rw [hlt']
          have hne : (c.1.1 + 1 : ℝ) ≠ 0 := by positivity
          rw [mul_right_comm, mul_inv_cancel₀ hne, one_mul]
      · simp only [hji, ↓reduceIte]
        have hnot : (c.2.1 j).1 ∉
            ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).1 :=
          fun hmem => hji ((hmem_iff i).mp hmem)
        rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hnot, mul_zero]
    simp_rw [hterm, ← Finset.sum_filter]
    exact chamber_upper_telescope (fun i => w.1.1.weights (c.2.1 i).1) j
  · have hzero : v ∉ w.1.1.weights.support := fun h => hv (w.2.1 h)
    rw [Finsupp.notMem_support_iff.mp hzero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : v ∉ ((nerveAt (chamberNerveSimplex vertices encode scale c)).obj i).1 := by
      intro hmem
      apply hv
      exact Finset.image_subset_image (Finset.filter_subset _ _) hmem
    rw [Convexity.StdSimplex.subBarycenter_weights_apply_eq_zero _ _ _ hnot, mul_zero]

end ChamberCover

/-- For any finite metric point cloud `(vertices, encode)` and scale `scale`,
the geometric realization of the Vietoris–Rips face-poset nerve is homeomorphic
to `memoryRipsGeometricRealization vertices encode scale`. -/
noncomputable def memoryRipsFaceNerve_homeomorph_geometric
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) :
    |(memoryRipsFaceNerveFiltration vertices encode).obj scale| ≃ₜ
      memoryRipsGeometricRealization vertices encode scale := by
  by_cases hne : vertices.Nonempty
  · let Φ := faceNerveRealizationToGeometric (memoryRipsComplex vertices encode scale)
    have hinj : Function.Injective Φ :=
      faceNerveRealizationToGeometric_injective (memoryRipsComplex vertices encode scale)
    have hsurj : Function.Surjective Φ := by
      intro w
      have hw : w ∈ ⋃ c : chamberFaces vertices encode scale,
          chamberSet vertices encode scale c := by
        rw [iUnion_chamberSet_eq_univ]
        exact Set.mem_univ w
      rcases Set.mem_iUnion.mp hw with ⟨c, hc⟩
      exact ⟨chamberInverseMap vertices encode scale c ⟨w, hc⟩,
        chamberInverseMap_right_inv vertices encode scale c ⟨w, hc⟩⟩
    let e : |(memoryRipsFaceNerveFiltration vertices encode).obj scale| ≃
        memoryRipsGeometricRealization vertices encode scale :=
      Equiv.ofBijective Φ ⟨hinj, hsurj⟩
    have hinv_cont : Continuous e.symm := by
      refine (locallyFinite_of_finite (chamberSet vertices encode scale)).continuous
        (iUnion_chamberSet_eq_univ vertices encode scale)
        (chamberSet_isClosed vertices encode scale) ?_
      intro c
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (chamberSet vertices encode scale c).domRestrict e.symm =
          chamberInverseMap vertices encode scale c := by
        ext ⟨w, hw⟩
        apply hinj
        have h1 : Φ (e.symm w) = w := e.apply_symm_apply w
        have h2 : Φ (chamberInverseMap vertices encode scale c ⟨w, hw⟩) = w :=
          chamberInverseMap_right_inv vertices encode scale c ⟨w, hw⟩
        exact h1.trans h2.symm
      rw [heq]
      exact chamberInverseMap_continuous vertices encode scale c
    exact
      { toEquiv := e
        continuous_toFun := Φ.hom.continuous
        continuous_invFun := hinv_cont }
  · have hempty : vertices = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hempty
    have hEmptyGeom : IsEmpty (memoryRipsGeometricRealization ∅ encode scale) := by
      refine ⟨fun w => ?_⟩
      have hne' := mem_faces_nonempty w.2
      have hsub := w.2.2.1
      rw [Finset.subset_empty] at hsub
      simp [hsub] at hne'
    have hEmptyNerve : IsEmpty |(memoryRipsFaceNerveFiltration ∅ encode).obj scale| := by
      refine ⟨fun p => ?_⟩
      obtain ⟨x, _, _, _⟩ := exists_nondegenerate_pos_weights
        (memoryRipsComplex ∅ encode scale) p
      have hne' := mem_faces_nonempty ((nerveAt x.simplex).obj 0).2
      have hsub := ((nerveAt x.simplex).obj 0).2.2.1
      rw [Finset.subset_empty] at hsub
      simp [hsub] at hne'
    letI := hEmptyGeom
    letI := hEmptyNerve
    exact
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_def.mpr fun _ _ => by
          convert isOpen_empty
          ext p
          exact (IsEmpty.false p).elim
        continuous_invFun := continuous_def.mpr fun _ _ => by
          convert isOpen_empty
          ext w
          exact (IsEmpty.false w).elim }

@[simp]
theorem memoryRipsFaceNerve_homeomorph_geometric_apply
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0)
    (p : |(memoryRipsFaceNerveFiltration vertices encode).obj scale|) :
    memoryRipsFaceNerve_homeomorph_geometric vertices encode scale p =
      faceNerveRealizationToGeometric (memoryRipsComplex vertices encode scale) p := by
  by_cases hne : vertices.Nonempty
  · rw [memoryRipsFaceNerve_homeomorph_geometric]
    simp only [hne, ↓reduceDIte]
    rfl
  · have hempty : vertices = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hempty
    obtain ⟨x, _, _, _⟩ := exists_nondegenerate_pos_weights
      (memoryRipsComplex ∅ encode scale) p
    have hne' := mem_faces_nonempty ((nerveAt x.simplex).obj 0).2
    have hsub := ((nerveAt x.simplex).obj 0).2.2.1
    rw [Finset.subset_empty] at hsub
    simp [hsub] at hne'

/-- The isomorphism in `TopCat.{u}` between `|memoryRipsFaceNerveFiltration|`
and `memoryRipsGeometricRealization` at each fixed scale. -/
noncomputable def memoryRipsFaceNerve_iso_geometric
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (scale : ℝ≥0) :
    SSet.toTop.obj ((memoryRipsFaceNerveFiltration vertices encode).obj scale) ≅
      memoryRipsGeometricRealization vertices encode scale :=
  TopCat.isoOfHomeo (memoryRipsFaceNerve_homeomorph_geometric vertices encode scale)

/-- The canonical realization map `memoryRipsFaceNerveToGeometric` is a natural
isomorphism in `ℝ≥0 ⥤ TopCat.{u}` between the topological realization of the
face-poset nerve filtration and the geometric Vietoris–Rips filtration. -/
noncomputable def memoryRipsFaceNerveFiltration_toTop_natIso_geometric
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) :
    memoryRipsFaceNerveFiltration vertices encode ⋙ SSet.toTop ≅
      memoryRipsGeometricFiltration vertices encode :=
  NatIso.ofComponents
    (fun scale => memoryRipsFaceNerve_iso_geometric vertices encode scale)
    (fun {r s} f => by
      have h_eq : ∀ scale,
          (memoryRipsFaceNerve_iso_geometric vertices encode scale).hom =
            (memoryRipsFaceNerveToGeometric vertices encode).app scale := by
        intro scale
        ext p
        exact memoryRipsFaceNerve_homeomorph_geometric_apply vertices encode scale p
      rw [h_eq r, h_eq s]
      exact (memoryRipsFaceNerveToGeometric vertices encode).naturality f)

/-- Compatibility square between vertex inclusion on the face-poset nerve
filtration and vertex inclusion on the geometric Vietoris–Rips filtration. -/
theorem memoryRipsFaceNerveToGeometric_vertex_inclusion_naturality
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    {vertices largerVertices : Finset V} (encode : V → X)
    (hvertices : vertices ⊆ largerVertices) :
    Functor.whiskerRight
        (Functor.whiskerRight
          (memoryRipsFacePosetDiagram_vertex_inclusion encode hvertices)
          PartOrd.nerveFunctor)
        SSet.toTop ≫
      memoryRipsFaceNerveToGeometric largerVertices encode =
    memoryRipsFaceNerveToGeometric vertices encode ≫
      memoryRipsGeometricFiltration_vertex_inclusion encode hvertices := by
  apply NatTrans.ext
  funext scale
  exact faceNerveRealizationToGeometric_naturality
    (memoryRipsComplex_mono_vertices encode scale hvertices)

/-- Compatibility square between `ε`-perturbation on the face-poset nerve
filtration and `ε`-perturbation on the geometric Vietoris–Rips filtration. -/
theorem memoryRipsFaceNerveToGeometric_encode_perturbation_naturality
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode other : V → X) (ε : ℝ≥0)
    (hclose : ∀ x ∈ vertices, dist (encode x) (other x) ≤ (ε : ℝ)) :
    Functor.whiskerRight
        (Functor.whiskerRight
          (memoryRipsFacePosetDiagram_encode_perturbation
            vertices encode other ε hclose)
          PartOrd.nerveFunctor)
        SSet.toTop ≫
      Functor.whiskerLeft (memoryRipsScaleShift ε)
        (memoryRipsFaceNerveToGeometric vertices other) =
    memoryRipsFaceNerveToGeometric vertices encode ≫
      memoryRipsGeometricFiltration_perturbation
        vertices encode other ε hclose := by
  apply NatTrans.ext
  funext r
  exact faceNerveRealizationToGeometric_naturality
    (memoryRipsComplex_mono_encode_perturbation
      (r := r) (ε := ε) vertices encode other hclose)

end Homeomorphism

/-! ## Part 4: Singular Homology Persistence & Diameter-Tail Contractibility -/

section HomologyAndContractibility

/-- Natural isomorphism between the singular homology persistence modules of
the face-poset nerve realization and of the geometric Vietoris–Rips filtration. -/
noncomputable def memoryRipsFaceNerveToTopHomology_natIso_geometric
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (k : ℕ) :
    memoryRipsFaceNerveFiltration vertices encode ⋙
        SSet.toTop ⋙
        (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
          AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ)) ≅
      memoryRipsGeometricFiltration vertices encode ⋙
        (AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
          AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ)) :=
  Functor.isoWhiskerRight
    (memoryRipsFaceNerveFiltration_toTop_natIso_geometric vertices encode)
    ((AlgebraicTopology.singularHomologyFunctor.{u, u, u + 1}
      AddCommGrpCat.{u} k).obj (AddCommGrpCat.of (ULift.{u} ℤ)))

/-- Above the point-cloud diameter, the geometric Vietoris–Rips realization of a
nonempty cloud is homeomorphic to the full standard simplex on `vertices`. -/
noncomputable def memoryRipsGeometricRealization_homeomorph_stdSimplex_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    memoryRipsGeometricRealization vertices encode scale ≃ₜ
      Convexity.StdSimplex ℝ {v : V // v ∈ vertices} := by
  classical
  let e : memoryRipsGeometricRealization vertices encode scale ≃
      Convexity.StdSimplex ℝ {v : V // v ∈ vertices} :=
    { toFun := fun w =>
        { weights := Finsupp.equivFunOnFinite.symm fun v => w.1.weights v.1
          nonneg := fun v => w.1.nonneg _
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            change ∑ v : {v : V // v ∈ vertices}, w.1.weights v.1 = 1
            have hsub : w.1.weights.support ⊆ vertices := w.2.2.1
            have hattach :
                (∑ v : {v : V // v ∈ vertices}, w.1.weights v.1) =
                  ∑ x ∈ vertices, w.1.weights x :=
              Finset.sum_coe_sort vertices (fun x => w.1.weights x)
            rw [hattach, ← Finset.sum_subset hsub (fun x _ hx => Finsupp.notMem_support_iff.mp hx)]
            simpa [Finsupp.sum] using w.1.total }
      invFun := fun t =>
        ⟨Convexity.StdSimplex.map Subtype.val t, by
          change (Convexity.StdSimplex.map Subtype.val t).weights.support ∈
            memoryRipsComplex vertices encode scale
          rw [memoryRipsComplex_faces_of_diameter_le vertices encode hscale]
          refine ⟨Convexity.StdSimplex.support_weights_nonempty _, ?_⟩
          intro v hv
          rw [Finsupp.mem_support_iff, Convexity.StdSimplex.weights_map] at hv
          by_contra hnot
          apply hv
          exact Finsupp.mapDomain_of_notMem_range _ v (fun ⟨u, hu⟩ => hnot (hu ▸ u.2))⟩
      left_inv := fun w => by
        apply Subtype.ext
        ext v
        simp only [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype,
          Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
        change (∑ x : {v : V // v ∈ vertices}, if x.1 = v then w.1.weights x.1 else 0) =
          w.1.weights v
        by_cases hv : v ∈ vertices
        · rw [Finset.sum_eq_single (⟨v, hv⟩ : {x : V // x ∈ vertices})]
          · simp
          · intro u _ huv
            rw [ite_eq_right]
            intro heq
            exact absurd (Subtype.ext heq) huv
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        · rw [Finset.sum_eq_zero]
          · have hnot : v ∉ w.1.weights.support := fun h => hv (w.2.2.1 h)
            exact (Finsupp.notMem_support_iff.mp hnot).symm
          · intro u _
            rw [ite_eq_right]
            intro heq
            exact absurd (heq ▸ u.2) hv
      right_inv := fun t => by
        ext v
        simp only [Convexity.StdSimplex.weights_map, Finsupp.mapDomain_fintype,
          Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
        change (∑ x : {v : V // v ∈ vertices}, if x.1 = v.1 then t.weights x else 0) = t.weights v
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv
          rw [ite_eq_right]
          intro heq
          exact absurd (Subtype.ext heq) huv
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim }
  have hcont_to : Continuous e := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ {v : V // v ∈ vertices}).continuous_iff,
      continuous_pi_iff]
    intro v
    exact (Convexity.StdSimplex.continuous_weights_apply ℝ v.1).comp continuous_subtype_val
  have hcont_inv : Continuous e.symm :=
    Continuous.subtype_mk
      (Convexity.StdSimplex.continuous_map ℝ (Subtype.val : {v : V // v ∈ vertices} → V)) _
  exact
    { toEquiv := e
      continuous_toFun := hcont_to
      continuous_invFun := hcont_inv }

/-- Above the point-cloud diameter, the geometric Vietoris–Rips realization of a
nonempty finite cloud is contractible. -/
theorem memoryRipsGeometricRealization_contractible_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    ContractibleSpace (memoryRipsGeometricRealization vertices encode scale) := by
  let M := {v : V // v ∈ vertices}
  have hM_ne : Nonempty M := ⟨⟨hvertices.choose, hvertices.choose_spec⟩⟩
  let f : Convexity.StdSimplex ℝ M → (M → ℝ) := fun t => t.weights
  let emb := Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ M
  have hrange : Convex ℝ (Set.range f) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    refine Convex.inter (convex_iInter fun i => ?_) ?_
    · intro x hx y hy a b ha hb _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
    · intro x hx y hy a b _ _ hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx, hy]
      linarith
  have hne : (Set.range f).Nonempty := ⟨f (Convexity.StdSimplex.single hM_ne.some), ⟨_, rfl⟩⟩
  have hconv_contract : ContractibleSpace (Set.range f) :=
    hrange.contractibleSpace hne
  let hstd_range : Convexity.StdSimplex ℝ M ≃ₜ Set.range f :=
    emb.isEmbedding.toHomeomorph
  have hstd_contract : ContractibleSpace (Convexity.StdSimplex ℝ M) := by
    have := hconv_contract
    exact hstd_range.contractibleSpace
  have := hstd_contract
  exact (memoryRipsGeometricRealization_homeomorph_stdSimplex_of_diameter_le
    vertices encode hscale).contractibleSpace

/-- Above the point-cloud diameter, the topological realization of the Rips
face-poset nerve of a nonempty finite cloud is contractible. -/
theorem memoryRipsFaceNerve_toTop_contractible_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    ContractibleSpace |(memoryRipsFaceNerveFiltration vertices encode).obj scale| := by
  have := memoryRipsGeometricRealization_contractible_of_diameter_le
    vertices encode hvertices hscale
  exact (memoryRipsFaceNerve_homeomorph_geometric vertices encode scale).contractibleSpace

end HomologyAndContractibility

end SelfReference.AgentMemoryTopology.PointCloud
