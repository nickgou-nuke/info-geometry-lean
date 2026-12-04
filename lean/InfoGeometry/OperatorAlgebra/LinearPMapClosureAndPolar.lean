/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import InfoGeometry.Canonical.FiniteMatrixTomitaPolar

set_option autoImplicit false

/-!
# Unbounded `LinearPMap` Closability, Adjoint Theory, and Polar Decomposition

Native Mathlib (`d13f23b7`) foundations for densely defined operators `T : E →ₗ.[𝕜] F`,
bridging `InfoGeometry.Canonical.FiniteMatrixTomitaPolar` and bounded CFC polar
factorization (`absOp`, `polarPartialIsometry`) to `UnboundedPolarDecompositionBoundary`
(`BUCKET 3`). Note: `FilteredGNSTomitaClosedOperator` uses conjugate-linear
`LinearPMap (starRingEnd ℂ)` and is excluded to keep active-index imports clean.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar

open scoped InnerProductSpace ComplexConjugate
open Submodule Filter Topology

section GraphInnerProduct

open LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Graph inner product `⟪x, y⟫ + ⟪T x, T y⟫` on the domain of `T : E →ₗ.[𝕜] F`. -/
def graphInner (T : E →ₗ.[𝕜] F) (x y : T.domain) : 𝕜 := ⟪(x : E), y⟫_𝕜 + ⟪T x, T y⟫_𝕜

lemma graphInner_self_re_eq (T : E →ₗ.[𝕜] F) (x : T.domain) :
    RCLike.re (graphInner T x x) = ‖(x : E)‖ ^ 2 + ‖T x‖ ^ 2 := by
  rw [graphInner, _root_.map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

lemma graphInner_self_nonneg (T : E →ₗ.[𝕜] F) (x : T.domain) :
    0 ≤ RCLike.re (graphInner T x x) := by rw [graphInner_self_re_eq]; positivity

/-- Reinterpret a submodule of `E × F` as a submodule of `WithLp 2 (E × F)`. -/
def graphSubmoduleToLp (M : Submodule 𝕜 (E × F)) : Submodule 𝕜 (WithLp 2 (E × F)) where
  carrier := {x | x.ofLp ∈ M}
  add_mem' ha hb := Submodule.add_mem M ha hb
  zero_mem' := Submodule.zero_mem M
  smul_mem' c _ hx := Submodule.smul_mem M c hx

lemma mem_iff_mem_graphSubmoduleToLp (M : Submodule 𝕜 (E × F)) (f : E × F) :
    f ∈ M ↔ WithLp.toLp 2 f ∈ graphSubmoduleToLp M := Iff.rfl

lemma graphSubmoduleToLp_closure (M : Submodule 𝕜 (E × F)) :
    graphSubmoduleToLp M.topologicalClosure = (graphSubmoduleToLp M).topologicalClosure := by
  let e : WithLp 2 (E × F) ≃L[𝕜] E × F := WithLp.prodContinuousLinearEquiv 2 𝕜 E F
  ext x
  change x.ofLp ∈ _root_.closure (M : Set (E × F)) ↔
    x ∈ _root_.closure (graphSubmoduleToLp M : Set (WithLp 2 (E × F)))
  have himg : (M : Set (E × F)) =
      e.symm.toHomeomorph ⁻¹' (graphSubmoduleToLp M : Set (WithLp 2 (E × F))) := rfl
  rw [himg, ← Homeomorph.preimage_closure e.symm.toHomeomorph]; rfl

lemma mem_graphSubmoduleToLp_closure_iff (M : Submodule 𝕜 (E × F)) (f : E × F) :
    f ∈ M.topologicalClosure ↔ WithLp.toLp 2 f ∈ (graphSubmoduleToLp M).topologicalClosure := by
  rw [← graphSubmoduleToLp_closure]; rfl

lemma mem_adjoint_iff_mem_graphSubmoduleToLp_orthogonal (M : Submodule 𝕜 (E × F)) (g : F × E) :
    g ∈ M.adjoint ↔ WithLp.toLp 2 (g.2, -g.1) ∈ (graphSubmoduleToLp M)ᗮ := by
  rw [Submodule.mem_adjoint_iff, Submodule.mem_orthogonal]
  constructor
  · intro h u hu
    have h' : ⟪u.snd, g.1⟫_𝕜 = ⟪u.fst, g.2⟫_𝕜 := sub_eq_zero.mp (h u.ofLp.1 u.ofLp.2 hu)
    simp [WithLp.prod_inner_apply, h']
  · intro h a b hab
    have h' := h (WithLp.toLp 2 (a, b)) ((mem_iff_mem_graphSubmoduleToLp M (a, b)).mp hab)
    simp only [WithLp.prod_inner_apply, inner_neg_right] at h'
    rw [← neg_eq_zero]; simpa [sub_eq_add_neg, add_comm] using h'

lemma mem_adjoint_adjoint_iff_mem_graphSubmoduleToLp_orthogonal_orthogonal
    (M : Submodule 𝕜 (E × F)) (f : E × F) :
    f ∈ M.adjoint.adjoint ↔ WithLp.toLp 2 f ∈ (graphSubmoduleToLp M)ᗮᗮ := by
  simp only [Submodule.mem_adjoint_iff]
  trans ∀ v : WithLp 2 (E × F),
      (∀ w ∈ graphSubmoduleToLp M, ⟪w, v⟫_𝕜 = 0) → ⟪v, WithLp.toLp 2 f⟫_𝕜 = 0
  · constructor
    · intro h v hv
      have h' := h (-v.ofLp.2) v.ofLp.1
      rw [inner_neg_left, sub_neg_eq_add] at h'
      apply h'; intro a b hab
      rw [inner_neg_right, neg_sub_left, neg_eq_zero]
      exact hv (WithLp.toLp 2 (a, b)) ((mem_iff_mem_graphSubmoduleToLp M (a, b)).mp hab)
    · intro h a b hab
      rw [sub_eq_add_neg, ← inner_neg_left]
      apply h (WithLp.toLp 2 (b, -a)); intro w hw
      have hw' : ⟪w.snd, a⟫_𝕜 = ⟪w.fst, b⟫_𝕜 := sub_eq_zero.mp (hab w.ofLp.1 w.ofLp.2 hw)
      simp [WithLp.prod_inner_apply, hw']
  simp only [← Submodule.mem_orthogonal]

lemma mem_closure_adjoint_iff_mem_graphSubmoduleToLp_closure_orthogonal
    (M : Submodule 𝕜 (E × F)) (g : F × E) :
    g ∈ M.topologicalClosure.adjoint ↔
      WithLp.toLp 2 (g.2, -g.1) ∈ (graphSubmoduleToLp M).topologicalClosureᗮ := by
  rw [mem_adjoint_iff_mem_graphSubmoduleToLp_orthogonal, graphSubmoduleToLp_closure]

/-- A `LinearPMap` on Hilbert spaces is closed iff its `WithLp 2` graph submodule is complete. -/
theorem isClosed_iff_completeSpace_graph [CompleteSpace E] [CompleteSpace F] (T : E →ₗ.[𝕜] F) :
    T.IsClosed ↔ CompleteSpace (graphSubmoduleToLp T.graph) := by
  let e : WithLp 2 (E × F) ≃L[𝕜] E × F := WithLp.prodContinuousLinearEquiv 2 𝕜 E F
  have himg : (graphSubmoduleToLp T.graph : Set (WithLp 2 (E × F))) =
      e ⁻¹' (T.graph : Set (E × F)) := rfl
  constructor
  · intro hT
    exact (show _root_.IsClosed (graphSubmoduleToLp T.graph : Set (WithLp 2 (E × F))) from by
      rw [himg]; exact hT.preimage e.continuous).completeSpace_coe
  · intro hcomp
    have hclosed_lp : _root_.IsClosed (graphSubmoduleToLp T.graph : Set (WithLp 2 (E × F))) :=
      (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
    rw [LinearPMap.IsClosed]
    have himg2 : (T.graph : Set (E × F)) =
        e.symm ⁻¹' (graphSubmoduleToLp T.graph : Set (WithLp 2 (E × F))) := rfl
    rw [himg2]; exact hclosed_lp.preimage e.symm.continuous

end GraphInnerProduct

section ClosabilityAndAdjoint

open LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- `T : E →ₗ.[𝕜] F` has a dense domain in `E`. -/
def HasDenseDomain (T : E →ₗ.[𝕜] F) : Prop := Dense (T.domain : Set E)

/-- `T : E →ₗ.[𝕜] F` is densely defined and closable. -/
def IsUnbounded (T : E →ₗ.[𝕜] F) : Prop := HasDenseDomain T ∧ T.IsClosable

lemma hasDenseDomain_closure {T : E →ₗ.[𝕜] F} (h : HasDenseDomain T) :
    HasDenseDomain T.closure := h.mono T.le_closure.1

lemma hasDenseDomain_smul {T : E →ₗ.[𝕜] F} (h : HasDenseDomain T) (c : 𝕜) :
    HasDenseDomain (c • T) := h

lemma adjoint_smul [CompleteSpace E] [CompleteSpace F]
    (T : E →ₗ.[𝕜] F) {c : 𝕜} (hc : c ≠ 0) : (c • T)† = star c • T† := by
  refine dExt ?_ fun x y hxy => ?_
  · ext z
    change Continuous (fun w : T.domain => ⟪z, c • T w⟫_𝕜) ↔
      Continuous (fun w : T.domain => ⟪z, T w⟫_𝕜)
    rw [show (fun w : T.domain => ⟪z, c • T w⟫_𝕜) = fun w : T.domain => c • ⟪z, T w⟫_𝕜 from
      funext fun w => by simp [inner_smul_right]]
    exact continuous_const_smul_iff₀ hc
  · by_cases h : Dense (T.domain : Set E)
    · refine adjoint_apply_eq (T := c • T) h x fun w => ?_
      simp [inner_smul_left, inner_smul_right, adjoint_isFormalAdjoint h y w, hxy]
    · simp [adjoint_apply_of_not_dense h y, adjoint_apply_of_not_dense (T := c • T) h x]

/-- A densely defined `LinearPMap` with a densely defined formal adjoint is closable. -/
theorem isClosable_of_exists_dense_formalAdjoint [CompleteSpace E] [CompleteSpace F]
    {T : E →ₗ.[𝕜] F} (h : HasDenseDomain T)
    (h_fadj : ∃ S : F →ₗ.[𝕜] E, HasDenseDomain S ∧ S.IsFormalAdjoint T) :
    T.IsClosable := by
  have h_adj : HasDenseDomain (T†) := by
    obtain ⟨S, hS, hS_fadj⟩ := h_fadj; exact hS.mono (hS_fadj.symm.le_adjoint h).1
  refine ⟨T††, ?_⟩; ext p
  rw [adjoint_graph_eq_graph_adjoint h_adj, adjoint_graph_eq_graph_adjoint h,
    mem_adjoint_adjoint_iff_mem_graphSubmoduleToLp_orthogonal_orthogonal,
    Submodule.orthogonal_orthogonal_eq_closure, mem_graphSubmoduleToLp_closure_iff]

/-- The adjoint of a densely defined closable operator is again densely defined and closable. -/
theorem isUnbounded_adjoint [CompleteSpace E] [CompleteSpace F]
    {T : E →ₗ.[𝕜] F} (h : IsUnbounded T) : IsUnbounded (T†) := by
  refine ⟨?_, (adjoint_isClosed h.1).isClosable⟩
  by_contra h_adj
  have h_ne_bot : T†.domainᗮ ≠ ⊥ := fun hbot => h_adj <| by
    have htop : (T†.domain).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.eq_top_iff']
      intro v u hu; rw [Submodule.mem_bot] at hu; rw [hu, inner_zero_left]
    rw [HasDenseDomain, dense_iff_closure_eq]
    exact congrArg (SetLike.coe : Submodule 𝕜 F → Set F) htop
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_ne_bot
  apply hx0
  refine T.closure.graph_fst_eq_zero_snd (x := (0 : E)) (x' := x) ?_ rfl
  rw [← h.2.graph_closure_eq_closure_graph, mem_graphSubmoduleToLp_closure_iff,
    ← Submodule.orthogonal_orthogonal_eq_closure,
    ← mem_adjoint_adjoint_iff_mem_graphSubmoduleToLp_orthogonal_orthogonal,
    ← adjoint_graph_eq_graph_adjoint h.1, mem_adjoint_iff_mem_graphSubmoduleToLp_orthogonal]
  intro u hu
  simp only [neg_zero, WithLp.prod_inner_apply, inner_zero_right, add_zero]
  exact hx u.fst (LinearPMap.mem_domain_of_mem_graph hu)

theorem adjoint_closure_eq_adjoint [CompleteSpace E] [CompleteSpace F]
    {T : E →ₗ.[𝕜] F} (h : IsUnbounded T) : T.closure† = T† := by
  refine LinearPMap.eq_of_eq_graph ?_; ext p
  rw [adjoint_graph_eq_graph_adjoint h.1, adjoint_graph_eq_graph_adjoint (hasDenseDomain_closure h.1),
    ← h.2.graph_closure_eq_closure_graph,
    mem_closure_adjoint_iff_mem_graphSubmoduleToLp_closure_orthogonal,
    Submodule.orthogonal_closure, mem_adjoint_iff_mem_graphSubmoduleToLp_orthogonal]

theorem adjoint_adjoint_eq_closure [CompleteSpace E] [CompleteSpace F]
    {T : E →ₗ.[𝕜] F} (h : IsUnbounded T) : T†† = T.closure := by
  refine LinearPMap.eq_of_eq_graph ?_; ext p
  rw [adjoint_graph_eq_graph_adjoint (isUnbounded_adjoint h).1, adjoint_graph_eq_graph_adjoint h.1,
    ← h.2.graph_closure_eq_closure_graph,
    mem_adjoint_adjoint_iff_mem_graphSubmoduleToLp_orthogonal_orthogonal,
    Submodule.orthogonal_orthogonal_eq_closure, mem_graphSubmoduleToLp_closure_iff]

theorem isClosed_iff_adjoint_adjoint_eq [CompleteSpace E] [CompleteSpace F]
    {T : E →ₗ.[𝕜] F} (h : IsUnbounded T) : T.IsClosed ↔ T†† = T := by
  rw [adjoint_adjoint_eq_closure h]
  exact ⟨fun hcl => LinearPMap.eq_of_eq_graph
    (h.2.graph_closure_eq_closure_graph.symm.trans hcl.submodule_topologicalClosure_eq),
    fun heq => heq ▸ h.2.closure_isClosed⟩

end ClosabilityAndAdjoint

section SymmetricAndSelfAdjoint

open LinearPMap

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An operator `T : H →ₗ.[𝕜] H` is symmetric iff `T.IsFormalAdjoint T`. -/
def IsSymmetric (T : H →ₗ.[𝕜] H) : Prop := T.IsFormalAdjoint T

theorem isSymmetric_iff_le_adjoint [CompleteSpace H] {T : H →ₗ.[𝕜] H} (h : HasDenseDomain T) :
    IsSymmetric T ↔ T ≤ T† :=
  ⟨fun hsym => hsym.le_adjoint h,
   fun hle x _ => (@hle.2 x ⟨x, hle.1 x.2⟩ rfl) ▸ adjoint_isFormalAdjoint h _ _⟩

theorem isClosable_of_isSymmetric [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) : T.IsClosable :=
  isClosable_iff_exists_closed_extension.mpr ⟨T†, adjoint_isClosed hd, hsym.le_adjoint hd⟩

theorem isSymmetric_of_le {T₁ T₂ : H →ₗ.[𝕜] H} (h₂ : IsSymmetric T₂) (hle : T₁ ≤ T₂) :
    IsSymmetric T₁ := fun x y =>
  (@hle.2 x ⟨x, hle.1 x.2⟩ rfl) ▸ (@hle.2 y ⟨y, hle.1 y.2⟩ rfl) ▸ h₂ ⟨x, hle.1 x.2⟩ ⟨y, hle.1 y.2⟩

theorem isSymmetric_closure [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) : IsSymmetric T.closure := by
  have hcl := isClosable_of_isSymmetric hsym hd
  have h_le_adj : T ≤ T† := hsym.le_adjoint hd
  have h_adj_closed : T†.IsClosed := adjoint_isClosed hd
  have h_closure_le_adj : T.closure ≤ T† := by
    have hcl_eq : T†.closure = T† := LinearPMap.eq_of_eq_graph
      (h_adj_closed.isClosable.graph_closure_eq_closure_graph.symm.trans
        h_adj_closed.submodule_topologicalClosure_eq)
    exact hcl_eq ▸ h_adj_closed.isClosable.closure_mono h_le_adj
  have h1 : T.closure ≤ T†† := by rw [← adjoint_adjoint_eq_closure ⟨hd, hcl⟩]
  intro x y
  have hy : T.closure y = T† ⟨y, h_closure_le_adj.1 y.2⟩ := @h_closure_le_adj.2 y ⟨y, h_closure_le_adj.1 y.2⟩ rfl
  have hx2 : T.closure x = T†† ⟨x, h1.1 x.2⟩ := @h1.2 x ⟨x, h1.1 x.2⟩ rfl
  rw [hx2, adjoint_isFormalAdjoint (hd.mono h_le_adj.1) ⟨x, h1.1 x.2⟩ ⟨y, h_closure_le_adj.1 y.2⟩, ← hy]

theorem isSelfAdjoint_iff_adjoint_domain_eq [CompleteSpace H] {T : H →ₗ.[𝕜] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) :
    IsSelfAdjoint T ↔ T†.domain = T.domain :=
  ⟨fun h => congrArg LinearPMap.domain h,
   fun hdom => (eq_of_le_of_domain_eq ((isSymmetric_iff_le_adjoint hd).mp hsym) hdom.symm).symm⟩

/-- Fundamental self-adjointness criterion: a densely defined symmetric complex operator
`T : H →ₗ.[ℂ] H` for which `T + i I` and `T - i I` are surjective is self-adjoint. -/
theorem isSelfAdjoint_of_surjective_add_sub_I {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hsym : IsSymmetric T) (hdense : HasDenseDomain T)
    (hadd : ∀ φ : H, ∃ ψ : T.domain, T ψ + Complex.I • (ψ : H) = φ)
    (hsub : ∀ φ : H, ∃ ψ : T.domain, T ψ - Complex.I • (ψ : H) = φ) :
    IsSelfAdjoint T := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : T ≤ T† := hsym.le_adjoint hdense
  refine le_antisymm (LinearPMap.le_of_eqLocus_ge fun w hw => ?_) hle
  let W : T†.domain := ⟨w, hw⟩
  obtain ⟨x, hx⟩ := hsub (T† W - Complex.I • (W : H))
  let X : T†.domain := ⟨x, hle.1 x.2⟩
  have hxeq : T† X = T x := (@hle.2 x X rfl).symm
  have hdiff : T† (W - X) = Complex.I • ((W - X : T†.domain) : H) := by
    rw [LinearPMap.map_sub, hxeq]
    change T† W - T x = Complex.I • (w - (x : H))
    rw [smul_sub, sub_eq_sub_iff_sub_eq_sub, hx]
  have hker : ∀ u : T†.domain, T† u = Complex.I • (u : H) → (u : H) = 0 := fun u hu => by
    obtain ⟨v, hv⟩ := hadd (u : H)
    suffices ⟪(u : H), T v + Complex.I • (v : H)⟫_ℂ = 0 from inner_self_eq_zero.mp (hv ▸ this)
    rw [inner_add_right, inner_smul_right, ← adjoint_isFormalAdjoint hdense u v, hu,
      inner_smul_left, Complex.conj_I]; ring
  have hwx : w = (x : H) := sub_eq_zero.mp (hker (W - X) hdiff)
  refine ⟨hw, hwx ▸ x.2, ?_⟩; subst hwx; exact hxeq

theorem isSelfAdjoint_of_range_eq_top {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hsym : IsSymmetric T) (hdense : HasDenseDomain T)
    (hadd : (T + Complex.I • ((LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)).toFun.range = ⊤)
    (hsub : (T - Complex.I • ((LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤)).toFun.range = ⊤) :
    IsSelfAdjoint T :=
  isSelfAdjoint_of_surjective_add_sub_I hsym hdense
    (fun φ => let ⟨ψ, hψ⟩ := LinearMap.range_eq_top.mp hadd φ; ⟨⟨(ψ : H), (Submodule.mem_inf.mp ψ.2).1⟩, hψ⟩)
    (fun φ => let ⟨ψ, hψ⟩ := LinearMap.range_eq_top.mp hsub φ; ⟨⟨(ψ : H), (Submodule.mem_inf.mp ψ.2).1⟩, hψ⟩)

end SymmetricAndSelfAdjoint

section FiniteMatrixTomitaBridge

/-- Direct bridge to the finite-matrix Tomita polar factorization `S_ρ = J ∘ Δ_ρ^{1/2}`. -/
theorem finiteMatrixTomitaPolar_eq {n : ℕ}
    (F : InfoGeometry.Canonical.FiniteMatrixTomitaPolar.PositiveRealDensityFactor n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    InfoGeometry.Canonical.FiniteMatrixTomitaPolar.tomitaOp F X =
      InfoGeometry.Canonical.FiniteMatrixTomitaPolar.modularConj
        (InfoGeometry.Canonical.FiniteMatrixTomitaPolar.modularSqrt F X) :=
  InfoGeometry.Canonical.FiniteMatrixTomitaPolar.tomita_polar_decomposition F X

end FiniteMatrixTomitaBridge

section BoundedCFCPolar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive square-root modulus `|T| := (T^* T)^{1/2}` via Mathlib's `CFC.sqrt`. -/
def absOp (T : H →L[ℂ] H) : H →L[ℂ] H := CFC.sqrt (star T * T)

theorem absOp_nonneg (T : H →L[ℂ] H) : 0 ≤ absOp T := CFC.sqrt_nonneg _
theorem absOp_isSelfAdjoint (T : H →L[ℂ] H) : IsSelfAdjoint (absOp T) := (absOp_nonneg T).isSelfAdjoint

theorem absOp_sq (T : H →L[ℂ] H) : absOp T * absOp T = star T * T :=
  CFC.sqrt_mul_sqrt_self (star T * T) (star_mul_self_nonneg T)

theorem norm_absOp_eq (T : H →L[ℂ] H) (x : H) : ‖absOp T x‖ = ‖T x‖ := by
  have hsq : ‖absOp T x‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (absOp T) x,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right T x]
    have hmul : ContinuousLinearMap.adjoint (absOp T) * absOp T =
        ContinuousLinearMap.adjoint T * T := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        (absOp_isSelfAdjoint T).star_eq]
      exact absOp_sq T
    change RCLike.re ⟪x, (ContinuousLinearMap.adjoint (absOp T) * absOp T) x⟫_ℂ =
      RCLike.re ⟪x, (ContinuousLinearMap.adjoint T * T) x⟫_ℂ
    rw [hmul]
  nlinarith [norm_nonneg (absOp T x), norm_nonneg (T x)]

private def absOpToRangeClosure (T : H →L[ℂ] H) :
    H →ₗ[ℂ] (absOp T).range.topologicalClosure :=
  LinearMap.codRestrict (absOp T).range.topologicalClosure (absOp T : H →ₗ[ℂ] H)
    fun x => Submodule.le_topologicalClosure (s := (absOp T).range) ⟨x, rfl⟩

private lemma denseRange_absOpToRangeClosure (T : H →L[ℂ] H) :
    DenseRange (absOpToRangeClosure T) := by
  rw [denseRange_iff_closure_range]; apply Set.Subset.antisymm (Set.subset_univ _)
  rintro ⟨y, hy⟩ _
  have hy' : y ∈ _root_.closure ((absOp T).range : Set H) := hy
  rw [Metric.mem_closure_iff] at hy' ⊢; intro ε hε
  obtain ⟨z, ⟨x, rfl⟩, hdist⟩ := hy' ε hε
  exact ⟨absOpToRangeClosure T x, ⟨x, rfl⟩, by rw [Subtype.dist_eq]; exact hdist⟩

private def polarIsometry (T : H →L[ℂ] H) :
    (absOp T).range.topologicalClosure →ₗᵢ[ℂ] H :=
  (T : H →ₗ[ℂ] H).extendOfIsometry (denseRange_absOpToRangeClosure T)
    (fun x => by simpa [absOpToRangeClosure] using (norm_absOp_eq T x).symm)

/-- Partial isometry `U` in the polar decomposition `T = U ∘L |T|`. -/
def polarPartialIsometry (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (polarIsometry T).toContinuousLinearMap ∘L
    (absOp T).range.topologicalClosure.orthogonalProjectionOnto

theorem polar_decomposition (T : H →L[ℂ] H) : polarPartialIsometry T ∘L absOp T = T := by
  ext x
  change polarIsometry T
      ((absOp T).range.topologicalClosure.orthogonalProjectionOnto (absOp T x)) = T x
  have hmem : absOp T x ∈ (absOp T).range.topologicalClosure :=
    Submodule.le_topologicalClosure (s := (absOp T).range) ⟨x, rfl⟩
  have hproj : (absOp T).range.topologicalClosure.orthogonalProjectionOnto (absOp T x) =
      absOpToRangeClosure T x :=
    (absOp T).range.topologicalClosure.orthogonalProjectionOnto_mem_subspace_eq_self ⟨absOp T x, hmem⟩
  rw [hproj]
  exact LinearMap.extendOfIsometry_eq (T : H →ₗ[ℂ] H)
    (denseRange_absOpToRangeClosure T)
    (fun y => by simpa [absOpToRangeClosure] using (norm_absOp_eq T y).symm) x

theorem polarPartialIsometry_adjoint_comp_self (T : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (polarPartialIsometry T) ∘L polarPartialIsometry T =
      (absOp T).range.topologicalClosure.starProjection := by
  ext x; apply ext_inner_right ℂ; intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪polarIsometry T ((absOp T).range.topologicalClosure.orthogonalProjectionOnto x),
      polarIsometry T ((absOp T).range.topologicalClosure.orthogonalProjectionOnto y)⟫_ℂ =
    ⟪(absOp T).range.topologicalClosure.starProjection x, y⟫_ℂ
  rw [(polarIsometry T).inner_map_map]
  change ⟪((absOp T).range.topologicalClosure.starProjection x : H),
      (absOp T).range.topologicalClosure.starProjection y⟫_ℂ =
    ⟪(absOp T).range.topologicalClosure.starProjection x, y⟫_ℂ
  rw [← Submodule.inner_starProjection_left_eq_right, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.mul_def,
    (Submodule.isIdempotentElem_starProjection (K := (absOp T).range.topologicalClosure)).eq]

theorem isStarProjection_polarPartialIsometry_adjoint_comp_self (T : H →L[ℂ] H) :
    IsStarProjection (ContinuousLinearMap.adjoint (polarPartialIsometry T) ∘L polarPartialIsometry T) := by
  rw [polarPartialIsometry_adjoint_comp_self]
  refine ⟨(absOp T).range.topologicalClosure.isIdempotentElem_starProjection, ?_⟩
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  exact (absOp T).range.topologicalClosure.starProjection_isSymmetric.clm_adjoint_eq

theorem polarPartialIsometry_isPartialIsometry (T : H →L[ℂ] H) :
    polarPartialIsometry T * star (polarPartialIsometry T) * polarPartialIsometry T =
      polarPartialIsometry T := by
  rw [mul_assoc, ContinuousLinearMap.star_eq_adjoint]
  change polarPartialIsometry T ∘L
      (ContinuousLinearMap.adjoint (polarPartialIsometry T) ∘L polarPartialIsometry T) =
    polarPartialIsometry T
  rw [polarPartialIsometry_adjoint_comp_self]; ext x
  change polarIsometry T ((absOp T).range.topologicalClosure.orthogonalProjectionOnto
      ((absOp T).range.topologicalClosure.starProjection x)) =
    polarIsometry T ((absOp T).range.topologicalClosure.orthogonalProjectionOnto x)
  congr 1; apply Subtype.ext
  change (absOp T).range.topologicalClosure.starProjection
      ((absOp T).range.topologicalClosure.starProjection x) =
    (absOp T).range.topologicalClosure.starProjection x
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    (Submodule.isIdempotentElem_starProjection (K := (absOp T).range.topologicalClosure)).eq]

theorem ker_polarPartialIsometry (T : H →L[ℂ] H) :
    LinearMap.ker (polarPartialIsometry T : H →ₗ[ℂ] H) = LinearMap.ker (T : H →ₗ[ℂ] H) := by
  ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  rw [← norm_eq_zero, ← norm_eq_zero (a := T x), ← norm_absOp_eq T x]
  have hnorm : ‖polarPartialIsometry T x‖ =
      ‖(absOp T).range.topologicalClosure.starProjection x‖ := by
    change ‖polarIsometry T ((absOp T).range.topologicalClosure.orthogonalProjectionOnto x)‖ =
      ‖(absOp T).range.topologicalClosure.orthogonalProjectionOnto x‖
    exact (polarIsometry T).norm_map _
  rw [hnorm, norm_eq_zero, norm_eq_zero, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range,
    ← ContinuousLinearMap.star_eq_adjoint, (absOp_isSelfAdjoint T).star_eq]
  rfl

end BoundedCFCPolar

section Bucket3UnboundedPolar

/-- Predicate encoding an unbounded closed polar decomposition `T = U |T|`. -/
def IsUnboundedPolarDecomposition {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T absOpP : H →ₗ.[ℂ] H) (partialIsometry : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint absOpP ∧ (∀ x : absOpP.domain, 0 ≤ (⟪(x : H), absOpP x⟫_ℂ).re) ∧
    absOpP.domain = T.domain ∧
    (∀ (x : T.domain) (hx : (x : H) ∈ absOpP.domain), ‖absOpP ⟨x.1, hx⟩‖ = ‖T x‖) ∧
    (ContinuousLinearMap.adjoint partialIsometry ∘L partialIsometry =
      (LinearMap.range absOpP.toFun).topologicalClosure.starProjection) ∧
    (∀ (x : T.domain) (hx : (x : H) ∈ absOpP.domain), partialIsometry (absOpP ⟨x.1, hx⟩) = T x)

/-- `BUCKET 3` boundary contract: unbounded closed polar decomposition `T = U |T|`. -/
def UnboundedPolarDecompositionBoundary {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →ₗ.[ℂ] H) : Prop :=
  T.IsClosed → HasDenseDomain T →
    ∃ (absOpP : H →ₗ.[ℂ] H) (partialIsometry : H →L[ℂ] H),
      IsUnboundedPolarDecomposition T absOpP partialIsometry

/-- Bounded operators `T : H →L[ℂ] H` satisfy `IsUnboundedPolarDecomposition`. -/
theorem bounded_isUnboundedPolarDecomposition {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) :
    IsUnboundedPolarDecomposition (T.toPMap ⊤) ((absOp T).toPMap ⊤) (polarPartialIsometry T) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
  · rw [LinearPMap.isSelfAdjoint_def,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ dense_univ,
      show ContinuousLinearMap.adjoint (absOp T) = absOp T by
        rw [← ContinuousLinearMap.star_eq_adjoint]; exact (absOp_isSelfAdjoint T).star_eq]
  · intro x
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (absOp_nonneg T)).re_inner_nonneg_right (x : H)
  · intro x _; exact norm_absOp_eq T (x : H)
  · rw [polarPartialIsometry_adjoint_comp_self]; congr 2; ext y
    exact ⟨fun ⟨z, hz⟩ => ⟨⟨z, trivial⟩, hz⟩, fun ⟨z, hz⟩ => ⟨z.1, hz⟩⟩
  · intro x _; exact congrArg (fun f : H →L[ℂ] H => f (x : H)) (polar_decomposition T)

end Bucket3UnboundedPolar

end InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
