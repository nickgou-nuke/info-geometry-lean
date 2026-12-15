/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Closed-Graph Peirce Projection & Tomita–Takesaki Polar Decomposition

Formalizes the von Neumann–Tomita–Takesaki bounded graph-projection polar decomposition for
arbitrary closed densely defined linear and antilinear operators on complex Hilbert spaces:

1. **Closed Densely Defined Linear Operators (`ClosedDenselyDefinedOp H K`):**
   Given a densely defined linear operator `T : dom →ₗ[ℂ] K` with closed graph
   `Γ(T) ≤ WithLp 2 (H × K)`, decomposes the orthogonal graph projection
   `P := T.graph.starProjection` into its four Peirce blocks:
   - `resolventR : H →L[ℂ] H` (`P₁₁`, representing `(1 + T⋆ T)⁻¹`)
   - `boundedOpB : H →L[ℂ] K` (`P₂₁`, representing `T (1 + T⋆ T)⁻¹`)
   - `offDiagU : K →L[ℂ] H` (`P₁₂ = adjoint boundedOpB`)
   - `rangeProjQ : K →L[ℂ] K` (`P₂₂`).
   Proves `resolventR x ∈ T.dom`, `T.toFun ⟨R x, _⟩ = B x`, `0 ≤ R ≤ 1`, `Function.Injective R`,
   and the exact algebraic Peirce identity `adjoint B ∘L B = R * (1 - R)`.

2. **Continuous Functional Calculus Modulus & Partial Isometry Polar Decomposition:**
   Since `0 ≤ R ≤ 1`, proves `spectrum ℝ R ⊆ Set.Icc 0 1`, defines
   `modFactor := cfc (fun r : ℝ => Real.sqrt (r * (1 - r))) R` (`|T|(1 + T⋆ T)⁻¹`),
   proves `modFactor * modFactor = R * (1 - R)`, `‖B x‖ = ‖modFactor x‖`, and constructs the
   bounded partial isometry `polarPartialIsometry : H →L[ℂ] K` via `LinearMap.extendOfNorm`
   satisfying:
   - `polar_factorization : polarPartialIsometry ∘L modFactor = boundedOpB`,
   - `toFun_resolventR_eq_polar : T (R x) = polarPartialIsometry (modFactor x)`,
   - `adjoint_polar_comp_polar : adjoint polarPartialIsometry ∘L polarPartialIsometry = P_{cl(range |T|(1+T⋆T)⁻¹)}`,
   - `polar_isPartialIsometry : U ∘L adjoint U ∘L U = U`.

3. **Conjugate Hilbert Space & Antilinear Tomita–Takesaki Polar Decomposition:**
   Constructs `ConjHilbert H`, lifts any closed densely defined antilinear operator
   `S : dom →ₛₗ[starRingEnd ℂ] H` to `ClosedDenselyDefinedOp H (ConjHilbert H)`, and extracts
   the bounded modular resolvent `modularResolvent` (`(1 + Δ)⁻¹`), `modularHalfBounded`
   (`Δ^{1/2}(1 + Δ)⁻¹`), and antilinear modular conjugation `modularConjugation : H →L⋆[ℂ] H`
   satisfying `S (R x) = J (modularHalfBounded x)` and anti-isometry `⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ`
   on `closure (range modularHalfBounded)`.
-/

namespace InfoGeometry.Analysis.TomitaGraphPolar

open scoped Topology InnerProductSpace ComplexConjugate

universe u

section ProdL2Blocks

variable (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private theorem prodL2_ext {H' K' : Type u} {p q : WithLp 2 (H' × K')}
    (h1 : (WithLp.ofLp p).1 = (WithLp.ofLp q).1)
    (h2 : (WithLp.ofLp p).2 = (WithLp.ofLp q).2) : p = q := by
  cases p
  cases q
  congr 1
  exact Prod.ext h1 h2

/-- Canonical isometric inclusion `H →L[ℂ] WithLp 2 (H × K)` into the first factor. -/
noncomputable def lpInl : H →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ H K)

/-- Canonical isometric inclusion `K →L[ℂ] WithLp 2 (H × K)` into the second factor. -/
noncomputable def lpInr : K →L[ℂ] WithLp 2 (H × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H K).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ H K)

/-- First coordinate projection `WithLp 2 (H × K) →L[ℂ] H`. -/
noncomputable def lpFst : WithLp 2 (H × K) →L[ℂ] H :=
  (ContinuousLinearMap.fst ℂ H K).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

/-- Second coordinate projection `WithLp 2 (H × K) →L[ℂ] K`. -/
noncomputable def lpSnd : WithLp 2 (H × K) →L[ℂ] K :=
  (ContinuousLinearMap.snd ℂ H K).comp
    (WithLp.prodContinuousLinearEquiv 2 ℂ H K).toContinuousLinearMap

@[simp]
theorem lpInl_apply (x : H) : lpInl H K x = WithLp.toLp 2 (x, (0 : K)) :=
  rfl

@[simp]
theorem lpInr_apply (y : K) : lpInr H K y = WithLp.toLp 2 ((0 : H), y) :=
  rfl

@[simp]
theorem lpFst_apply (p : WithLp 2 (H × K)) : lpFst H K p = (WithLp.ofLp p).1 :=
  rfl

@[simp]
theorem lpSnd_apply (p : WithLp 2 (H × K)) : lpSnd H K p = (WithLp.ofLp p).2 :=
  rfl

theorem lpInl_add_lpInr (p : WithLp 2 (H × K)) :
    lpInl H K (lpFst H K p) + lpInr H K (lpSnd H K p) = p :=
  prodL2_ext (by simp) (by simp)

theorem lpInl_comp_lpFst_add_lpInr_comp_lpSnd :
    (lpInl H K).comp (lpFst H K) + (lpInr H K).comp (lpSnd H K) = 1 := by
  ext p
  exact lpInl_add_lpInr H K p

@[simp]
theorem norm_lpInl (x : H) : ‖lpInl H K x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp

@[simp]
theorem norm_lpInr (y : K) : ‖lpInr H K y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp

section Adjoints

variable [CompleteSpace H] [CompleteSpace K]

@[simp]
theorem adjoint_lpInl : ContinuousLinearMap.adjoint (lpInl H K) = lpFst H K := by
  ext p
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [WithLp.prod_inner_apply]

@[simp]
theorem adjoint_lpInr : ContinuousLinearMap.adjoint (lpInr H K) = lpSnd H K := by
  ext p
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [WithLp.prod_inner_apply]

@[simp]
theorem adjoint_lpFst : ContinuousLinearMap.adjoint (lpFst H K) = lpInl H K := by
  rw [← adjoint_lpInl H K, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem adjoint_lpSnd : ContinuousLinearMap.adjoint (lpSnd H K) = lpInr H K := by
  rw [← adjoint_lpInr H K, ContinuousLinearMap.adjoint_adjoint]

end Adjoints

end ProdL2Blocks

section LinearGraphPolar

/-- A closed, densely defined linear operator `T : dom →ₗ[ℂ] K` between complex Hilbert spaces. -/
structure ClosedDenselyDefinedOp (H K : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  /-- Domain submodule `D(T) ≤ H`. -/
  dom : Submodule ℂ H
  /-- Density of the domain in `H`. -/
  dense_dom : Dense (dom : Set H)
  /-- Action of the linear operator on its domain. -/
  toFun : dom →ₗ[ℂ] K
  /-- Closedness of the graph in `WithLp 2 (H × K)`. -/
  isClosed_graph :
    IsClosed {p : WithLp 2 (H × K) |
      ∃ hx : (WithLp.ofLp p).1 ∈ dom, toFun ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2}

namespace ClosedDenselyDefinedOp

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Graph submodule `Γ(T) ≤ WithLp 2 (H × K)`. -/
def graph (T : ClosedDenselyDefinedOp H K) : Submodule ℂ (WithLp 2 (H × K)) where
  carrier :=
    {p : WithLp 2 (H × K) |
      ∃ hx : (WithLp.ofLp p).1 ∈ T.dom, T.toFun ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2}
  add_mem' := by
    rintro p q ⟨hp, hpEq⟩ ⟨hq, hqEq⟩
    refine ⟨T.dom.add_mem hp hq, ?_⟩
    have hSum :
        (⟨(WithLp.ofLp (p + q)).1, T.dom.add_mem hp hq⟩ : T.dom) =
          ⟨(WithLp.ofLp p).1, hp⟩ + ⟨(WithLp.ofLp q).1, hq⟩ := by
      ext; rfl
    rw [hSum, map_add, hpEq, hqEq]
    rfl
  zero_mem' := ⟨T.dom.zero_mem, by
    have hZ : (⟨(WithLp.ofLp (0 : WithLp 2 (H × K))).1, T.dom.zero_mem⟩ : T.dom) = 0 := by
      ext; rfl
    rw [hZ, map_zero]
    rfl⟩
  smul_mem' := by
    rintro c p ⟨hp, hpEq⟩
    refine ⟨T.dom.smul_mem c hp, ?_⟩
    have hSmul :
        (⟨(WithLp.ofLp (c • p)).1, T.dom.smul_mem c hp⟩ : T.dom) =
          c • ⟨(WithLp.ofLp p).1, hp⟩ := by
      ext; rfl
    rw [hSmul, map_smul, hpEq]
    rfl

@[simp]
theorem mem_graph_iff (T : ClosedDenselyDefinedOp H K) (p : WithLp 2 (H × K)) :
    p ∈ T.graph ↔
      ∃ hx : (WithLp.ofLp p).1 ∈ T.dom, T.toFun ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2 :=
  Iff.rfl

instance instCompleteGraph (T : ClosedDenselyDefinedOp H K) : CompleteSpace T.graph :=
  T.isClosed_graph.completeSpace_coe

/-- Orthogonal projection `P_Γ(T)` onto the closed graph `Γ(T) ⊆ WithLp 2 (H × K)`. -/
noncomputable def graphProj (T : ClosedDenselyDefinedOp H K) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  T.graph.starProjection

/-- Top-left Peirce block `R := P₁₁ : H →L[ℂ] H`, representing `(1 + T⋆ T)⁻¹`. -/
noncomputable def resolventR (T : ClosedDenselyDefinedOp H K) : H →L[ℂ] H :=
  (lpFst H K).comp (T.graphProj.comp (lpInl H K))

/-- Bottom-left Peirce block `B := P₂₁ : H →L[ℂ] K`, representing `T (1 + T⋆ T)⁻¹`. -/
noncomputable def boundedOpB (T : ClosedDenselyDefinedOp H K) : H →L[ℂ] K :=
  (lpSnd H K).comp (T.graphProj.comp (lpInl H K))

/-- Top-right Peirce block `U := P₁₂ : K →L[ℂ] H`. -/
noncomputable def offDiagU (T : ClosedDenselyDefinedOp H K) : K →L[ℂ] H :=
  (lpFst H K).comp (T.graphProj.comp (lpInr H K))

/-- Bottom-right Peirce block `Q := P₂₂ : K →L[ℂ] K`. -/
noncomputable def rangeProjQ (T : ClosedDenselyDefinedOp H K) : K →L[ℂ] K :=
  (lpSnd H K).comp (T.graphProj.comp (lpInr H K))

theorem graphProj_lpInl_eq (T : ClosedDenselyDefinedOp H K) (x : H) :
    T.graphProj (lpInl H K x) =
      WithLp.toLp 2 (T.resolventR x, T.boundedOpB x) :=
  prodL2_ext rfl rfl

theorem resolventR_mem_dom (T : ClosedDenselyDefinedOp H K) (x : H) :
    T.resolventR x ∈ T.dom := by
  have hMem : T.graphProj (lpInl H K x) ∈ T.graph :=
    Submodule.starProjection_apply_mem T.graph (lpInl H K x)
  rw [mem_graph_iff] at hMem
  rcases hMem with ⟨hx, _⟩
  exact hx

theorem toFun_resolventR (T : ClosedDenselyDefinedOp H K) (x : H) :
    T.toFun ⟨T.resolventR x, T.resolventR_mem_dom x⟩ = T.boundedOpB x := by
  have hMem : T.graphProj (lpInl H K x) ∈ T.graph :=
    Submodule.starProjection_apply_mem T.graph (lpInl H K x)
  rw [mem_graph_iff] at hMem
  rcases hMem with ⟨hx, hEq⟩
  have hSub :
      (⟨T.resolventR x, T.resolventR_mem_dom x⟩ : T.dom) =
        ⟨(WithLp.ofLp (T.graphProj (lpInl H K x))).1, hx⟩ := by
    ext; rfl
  rw [hSub, hEq]
  rfl

theorem offDiagU_eq_adjoint_boundedOpB (T : ClosedDenselyDefinedOp H K) :
    T.offDiagU = ContinuousLinearMap.adjoint T.boundedOpB := by
  unfold offDiagU boundedOpB
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_lpInl, adjoint_lpSnd]
  have hPAdj : ContinuousLinearMap.adjoint T.graphProj = T.graphProj := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (isStarProjection_starProjection (U := T.graph)).isSelfAdjoint.star_eq
  rw [hPAdj, ContinuousLinearMap.comp_assoc]

theorem resolventR_isSelfAdjoint (T : ClosedDenselyDefinedOp H K) :
    IsSelfAdjoint T.resolventR := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  unfold resolventR
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_lpInl, adjoint_lpFst]
  have hPAdj : ContinuousLinearMap.adjoint T.graphProj = T.graphProj := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (isStarProjection_starProjection (U := T.graph)).isSelfAdjoint.star_eq
  rw [hPAdj, ContinuousLinearMap.comp_assoc]

private theorem starProjection_isPositive {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : Submodule ℂ E) [U.HasOrthogonalProjection] :
    U.starProjection.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro z
  have hEq : ⟪U.starProjection z, z⟫_ℂ = ((‖U.starProjection z‖ ^ 2 : ℝ) : ℂ) := by
    have hPP : U.starProjection (U.starProjection z) = U.starProjection z :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U z)
    calc
      ⟪U.starProjection z, z⟫_ℂ
          = ⟪U.starProjection (U.starProjection z), z⟫_ℂ := by rw [hPP]
      _ = ⟪U.starProjection z, U.starProjection z⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right U (U.starProjection z) z
      _ = ((‖U.starProjection z‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]
            norm_cast
  rw [hEq, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

theorem resolventR_isPositive (T : ClosedDenselyDefinedOp H K) :
    T.resolventR.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hEq :
      ⟪T.resolventR x, x⟫_ℂ = ⟪T.graphProj (lpInl H K x), lpInl H K x⟫_ℂ := by
    change ⟪lpFst H K (T.graphProj (lpInl H K x)), x⟫_ℂ = _
    rw [← adjoint_lpInl H K, ContinuousLinearMap.adjoint_inner_left]
  rw [hEq]
  exact (ContinuousLinearMap.isPositive_iff_complex T.graphProj).mp
    (starProjection_isPositive T.graph) (lpInl H K x)

theorem resolventR_nonneg (T : ClosedDenselyDefinedOp H K) : 0 ≤ T.resolventR := by
  rw [ContinuousLinearMap.le_def, sub_zero]
  exact T.resolventR_isPositive

theorem one_sub_resolventR_isPositive (T : ClosedDenselyDefinedOp H K) :
    (1 - T.resolventR).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hEq :
      ⟪(1 - T.resolventR) x, x⟫_ℂ =
        ⟪(1 - T.graphProj) (lpInl H K x), lpInl H K x⟫_ℂ := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, sub_apply, one_apply_eq_self, inner_sub_left]
    have h1 : ⟪x, x⟫_ℂ = ⟪lpInl H K x, lpInl H K x⟫_ℂ := by
      simp [lpInl_apply]
    have h2 : ⟪T.resolventR x, x⟫_ℂ = ⟪T.graphProj (lpInl H K x), lpInl H K x⟫_ℂ := by
      change ⟪lpFst H K (T.graphProj (lpInl H K x)), x⟫_ℂ = _
      rw [← adjoint_lpInl H K, ContinuousLinearMap.adjoint_inner_left]
    rw [h1, h2]
  have hOrthoProj : (1 : WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)) - T.graphProj =
      T.graphᗮ.starProjection := by
    change 1 - T.graph.starProjection = T.graphᗮ.starProjection
    exact (Submodule.starProjection_orthogonal' T.graph).symm
  rw [hEq, hOrthoProj]
  exact (ContinuousLinearMap.isPositive_iff_complex T.graphᗮ.starProjection).mp
    (starProjection_isPositive T.graphᗮ) (lpInl H K x)

theorem resolventR_le_one (T : ClosedDenselyDefinedOp H K) : T.resolventR ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  exact T.one_sub_resolventR_isPositive

/-- **Fundamental Bounded Graph-Peirce Identity:** `B⋆ B = R (1 - R)`. -/
theorem adjoint_boundedOpB_comp_boundedOpB (T : ClosedDenselyDefinedOp H K) :
    (ContinuousLinearMap.adjoint T.boundedOpB).comp T.boundedOpB =
      T.resolventR * (1 - T.resolventR) := by
  have hIdem : T.graphProj.comp T.graphProj = T.graphProj :=
    (isStarProjection_starProjection (U := T.graph)).isIdempotentElem.eq
  have hSplit : (lpInl H K).comp (lpFst H K) + (lpInr H K).comp (lpSnd H K) = 1 :=
    lpInl_comp_lpFst_add_lpInr_comp_lpSnd H K
  have hSum :
      T.resolventR * T.resolventR + T.offDiagU.comp T.boundedOpB = T.resolventR := by
    calc
      T.resolventR * T.resolventR + T.offDiagU.comp T.boundedOpB
          = (lpFst H K).comp (T.graphProj.comp (((lpInl H K).comp (lpFst H K) +
              (lpInr H K).comp (lpSnd H K)).comp (T.graphProj.comp (lpInl H K)))) := by
            ext x
            simp only [resolventR, offDiagU, boundedOpB, ContinuousLinearMap.mul_def,
              add_apply, ContinuousLinearMap.comp_apply, map_add]
      _ = (lpFst H K).comp (T.graphProj.comp
            ((ContinuousLinearMap.id ℂ (WithLp 2 (H × K))).comp
              (T.graphProj.comp (lpInl H K)))) := by
            rw [hSplit]
            rfl
      _ = (lpFst H K).comp ((T.graphProj.comp T.graphProj).comp (lpInl H K)) := by
            simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
      _ = T.resolventR := by
            rw [hIdem]
            rfl
  rw [← offDiagU_eq_adjoint_boundedOpB T]
  calc
    T.offDiagU.comp T.boundedOpB
        = T.resolventR - T.resolventR * T.resolventR := eq_sub_of_add_eq' hSum
    _ = T.resolventR * (1 - T.resolventR) := by
        rw [mul_sub, mul_one]

/-- Density of `D(T)` implies `R = (1 + T⋆ T)⁻¹` is injective. -/
theorem resolventR_injective (T : ClosedDenselyDefinedOp H K) :
    Function.Injective T.resolventR := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hInnerZero : ⟪T.graphProj (lpInl H K x), lpInl H K x⟫_ℂ = 0 := by
    have hEq :
        ⟪T.resolventR x, x⟫_ℂ = ⟪T.graphProj (lpInl H K x), lpInl H K x⟫_ℂ := by
      change ⟪lpFst H K (T.graphProj (lpInl H K x)), x⟫_ℂ = _
      rw [← adjoint_lpInl H K, ContinuousLinearMap.adjoint_inner_left]
    rw [← hEq, hx, inner_zero_left]
  have hNormSq : ⟪T.graphProj (lpInl H K x), lpInl H K x⟫_ℂ =
      ((‖T.graphProj (lpInl H K x)‖ : ℝ) ^ 2 : ℂ) := by
    have hPP : T.graphProj (T.graphProj (lpInl H K x)) = T.graphProj (lpInl H K x) :=
      Submodule.starProjection_eq_self_iff.mpr
        (Submodule.starProjection_apply_mem T.graph (lpInl H K x))
    calc
      ⟪T.graphProj (lpInl H K x), lpInl H K x⟫_ℂ
          = ⟪T.graphProj (T.graphProj (lpInl H K x)), lpInl H K x⟫_ℂ := by rw [hPP]
      _ = ⟪T.graphProj (lpInl H K x), T.graphProj (lpInl H K x)⟫_ℂ :=
            Submodule.inner_starProjection_left_eq_right T.graph (T.graphProj (lpInl H K x))
              (lpInl H K x)
      _ = ((‖T.graphProj (lpInl H K x)‖ : ℝ) ^ 2 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]
            norm_cast
  have hProjZero : T.graphProj (lpInl H K x) = 0 := by
    rw [hNormSq] at hInnerZero
    have hRealSq : ‖T.graphProj (lpInl H K x)‖ ^ 2 = 0 := by exact_mod_cast hInnerZero
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hRealSq)
  have hOrtho : lpInl H K x ∈ T.graphᗮ :=
    (Submodule.starProjection_apply_eq_zero_iff T.graph).mp hProjZero
  have hDomZero : ∀ d ∈ (T.dom : Set H), ⟪x, d⟫_ℂ = 0 := by
    intro d hd
    let p : WithLp 2 (H × K) := WithLp.toLp 2 (d, T.toFun ⟨d, hd⟩)
    have hp : p ∈ T.graph := ⟨hd, rfl⟩
    have hInn : ⟪p, lpInl H K x⟫_ℂ = 0 := hOrtho p hp
    have hInn' : ⟪d, x⟫_ℂ = 0 := by
      simpa [p, WithLp.prod_inner_apply] using hInn
    rw [← inner_conj_symm, hInn', map_zero]
  have hAllZero : ∀ y : H, ⟪x, y⟫_ℂ = 0 := by
    intro y
    have hy : y ∈ closure (T.dom : Set H) := by
      rw [T.dense_dom.closure_eq]
      exact Set.mem_univ y
    have hSub : (T.dom : Set H) ⊆ {y : H | ⟪x, y⟫_ℂ = 0} := fun d hd => hDomZero d hd
    exact closure_minimal hSub
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hy
  exact inner_self_eq_zero.mp (hAllZero x)

/-! ### Bounded Functional Calculus Modulus `|T|(1 + T⋆ T)⁻¹` & Polar Partial Isometry -/

theorem spectrum_resolventR_subset_Icc (T : ClosedDenselyDefinedOp H K) :
    spectrum ℝ T.resolventR ⊆ Set.Icc 0 1 := by
  intro r hr
  refine ⟨?_, ?_⟩
  · exact spectrum_nonneg_of_nonneg T.resolventR_nonneg hr
  · have hOneSub : 0 ≤ (1 - T.resolventR) := sub_nonneg.mpr T.resolventR_le_one
    have hMemSub : 1 - r ∈ spectrum ℝ (1 - T.resolventR) := by
      rw [spectrum.mem_iff] at hr ⊢
      intro hUnit
      apply hr
      have hEq :
          algebraMap ℝ (H →L[ℂ] H) r - T.resolventR =
            -(algebraMap ℝ (H →L[ℂ] H) (1 - r) - (1 - T.resolventR)) := by
        simp only [map_sub, map_one]
        abel
      rw [hEq]
      exact hUnit.neg
    have hPos : 0 ≤ 1 - r := spectrum_nonneg_of_nonneg hOneSub hMemSub
    linarith

/-- Modulus factor `M := |T| (1 + T⋆ T)⁻¹ = √(R (1 - R))` defined via bounded CFC. -/
noncomputable def modFactor (T : ClosedDenselyDefinedOp H K) : H →L[ℂ] H :=
  cfc (fun r : ℝ => Real.sqrt (r * (1 - r))) T.resolventR

theorem modFactor_isSelfAdjoint (T : ClosedDenselyDefinedOp H K) :
    IsSelfAdjoint T.modFactor :=
  cfc_predicate (fun r : ℝ => Real.sqrt (r * (1 - r))) T.resolventR

theorem modFactor_mul_self (T : ClosedDenselyDefinedOp H K) :
    T.modFactor * T.modFactor = T.resolventR * (1 - T.resolventR) := by
  unfold modFactor
  have hCont : ContinuousOn (fun r : ℝ => Real.sqrt (r * (1 - r))) (spectrum ℝ T.resolventR) :=
    (continuous_id.mul (continuous_const.sub continuous_id)).sqrt.continuousOn
  rw [← cfc_mul (fun r => Real.sqrt (r * (1 - r))) (fun r => Real.sqrt (r * (1 - r))) T.resolventR hCont hCont]
  have hEqOn :
      (spectrum ℝ T.resolventR).EqOn
        (fun r => Real.sqrt (r * (1 - r)) * Real.sqrt (r * (1 - r)))
        (fun r => r * (1 - r)) := by
    intro r hr
    rcases T.spectrum_resolventR_subset_Icc hr with ⟨hr0, hr1⟩
    have hNonneg : 0 ≤ r * (1 - r) := mul_nonneg hr0 (sub_nonneg.mpr hr1)
    exact Real.mul_self_sqrt hNonneg
  rw [cfc_congr hEqOn]
  have hSA : IsSelfAdjoint T.resolventR := T.resolventR_isSelfAdjoint
  have hC1 : ContinuousOn (fun r : ℝ => r) (spectrum ℝ T.resolventR) := continuous_id.continuousOn
  have hC2 : ContinuousOn (fun r : ℝ => 1 - r) (spectrum ℝ T.resolventR) :=
    (continuous_const.sub continuous_id).continuousOn
  rw [cfc_mul _ _ T.resolventR hC1 hC2, cfc_id' ℝ T.resolventR,
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) T.resolventR continuousOn_const hC1,
    cfc_const_one ℝ T.resolventR, cfc_id' ℝ T.resolventR]

theorem norm_boundedOpB_eq_norm_modFactor (T : ClosedDenselyDefinedOp H K) (x : H) :
    ‖T.boundedOpB x‖ = ‖T.modFactor x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
  push_cast
  have hL :
      (‖T.boundedOpB x‖ : ℂ) ^ 2 =
        ⟪x, ((ContinuousLinearMap.adjoint T.boundedOpB).comp T.boundedOpB) x⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    simp
  have hR : (‖T.modFactor x‖ : ℂ) ^ 2 = ⟪x, (T.modFactor * T.modFactor) x⟫_ℂ := by
    have hAdj : ContinuousLinearMap.adjoint T.modFactor = T.modFactor := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact T.modFactor_isSelfAdjoint.star_eq
    calc
      (‖T.modFactor x‖ : ℂ) ^ 2 = ⟪T.modFactor x, T.modFactor x⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]
            simp
      _ = ⟪x, ContinuousLinearMap.adjoint T.modFactor (T.modFactor x)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right T.modFactor x (T.modFactor x)).symm
      _ = ⟪x, (T.modFactor * T.modFactor) x⟫_ℂ := by
            rw [hAdj, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  rw [hL, hR, T.adjoint_boundedOpB_comp_boundedOpB, T.modFactor_mul_self]

/-- Closure of the range of `modFactor = |T| (1 + T⋆ T)⁻¹`. -/
noncomputable def modRangeClosure (T : ClosedDenselyDefinedOp H K) : Submodule ℂ H :=
  (LinearMap.range T.modFactor.toLinearMap).topologicalClosure

instance instCompleteModRangeClosure (T : ClosedDenselyDefinedOp H K) :
    CompleteSpace T.modRangeClosure :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Linear map `H →ₗ[ℂ] modRangeClosure` given by projecting `modFactor x` into the range closure. -/
noncomputable def modRangeProjMap (T : ClosedDenselyDefinedOp H K) :
    H →ₗ[ℂ] T.modRangeClosure :=
  (T.modRangeClosure.orthogonalProjectionOnto.toLinearMap).comp T.modFactor.toLinearMap

theorem modRangeProjMap_coe (T : ClosedDenselyDefinedOp H K) (x : H) :
    (T.modRangeProjMap x : H) = T.modFactor x := by
  change (T.modRangeClosure.starProjection (T.modFactor x) : H) = T.modFactor x
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))

theorem denseRange_modRangeProjMap (T : ClosedDenselyDefinedOp H K) :
    DenseRange T.modRangeProjMap := by
  rw [denseRange_iff_closure_range]
  apply Set.Subset.antisymm (Set.subset_univ _)
  rintro ⟨u, hu⟩ _
  change u ∈ closure (LinearMap.range T.modFactor.toLinearMap : Set H) at hu
  rw [Metric.mem_closure_iff] at hu ⊢
  intro ε hε
  rcases hu ε hε with ⟨y, ⟨x, rfl⟩, hxy⟩
  refine ⟨T.modRangeProjMap x, ⟨x, rfl⟩, ?_⟩
  change dist u (T.modRangeProjMap x : H) < ε
  rw [modRangeProjMap_coe]
  exact hxy

theorem norm_boundedOpB_eq_norm_modRangeProjMap (T : ClosedDenselyDefinedOp H K) (x : H) :
    ‖T.boundedOpB x‖ = ‖T.modRangeProjMap x‖ := by
  rw [T.norm_boundedOpB_eq_norm_modFactor x]
  change ‖T.modFactor x‖ = ‖(T.modRangeProjMap x : H)‖
  rw [modRangeProjMap_coe]

/-- Restriction of the polar partial isometry to `closure (range |T| (1 + T⋆ T)⁻¹)`. -/
noncomputable def polarOnRangeClosure (T : ClosedDenselyDefinedOp H K) :
    T.modRangeClosure →L[ℂ] K :=
  T.boundedOpB.toLinearMap.extendOfNorm T.modRangeProjMap

theorem norm_polarOnRangeClosure (T : ClosedDenselyDefinedOp H K) (u : T.modRangeClosure) :
    ‖T.polarOnRangeClosure u‖ = ‖u‖ := by
  have hDense : DenseRange T.modRangeProjMap := T.denseRange_modRangeProjMap
  have hBound : ∃ C : ℝ, ∀ x : H, ‖T.boundedOpB x‖ ≤ C * ‖T.modRangeProjMap x‖ :=
    ⟨1, fun x => by rw [one_mul, T.norm_boundedOpB_eq_norm_modRangeProjMap x]⟩
  refine hDense.induction ?_ (isClosed_eq T.polarOnRangeClosure.continuous.norm continuous_norm) u
  rintro _ ⟨x, rfl⟩
  have hEq := LinearMap.extendOfNorm_eq hDense hBound x
  unfold polarOnRangeClosure
  simpa [hEq] using T.norm_boundedOpB_eq_norm_modRangeProjMap x

/-- Global **polar partial isometry** `U : H →L[ℂ] K`, acting isometrically on
`closure (range |T| (1 + T⋆ T)⁻¹)` and vanishing on its orthogonal complement. -/
noncomputable def polarPartialIsometry (T : ClosedDenselyDefinedOp H K) : H →L[ℂ] K :=
  T.polarOnRangeClosure.comp T.modRangeClosure.orthogonalProjectionOnto

/-- **Bounded Polar Factorization:** `U ∘ |T|(1 + T⋆ T)⁻¹ = T (1 + T⋆ T)⁻¹`. -/
theorem polar_factorization (T : ClosedDenselyDefinedOp H K) :
    T.polarPartialIsometry.comp T.modFactor = T.boundedOpB := by
  have hDense : DenseRange T.modRangeProjMap := T.denseRange_modRangeProjMap
  have hBound : ∃ C : ℝ, ∀ x : H, ‖T.boundedOpB x‖ ≤ C * ‖T.modRangeProjMap x‖ :=
    ⟨1, fun x => by rw [one_mul, T.norm_boundedOpB_eq_norm_modRangeProjMap x]⟩
  ext x
  change T.polarOnRangeClosure (T.modRangeClosure.orthogonalProjectionOnto (T.modFactor x)) =
    T.boundedOpB x
  exact LinearMap.extendOfNorm_eq hDense hBound x

/-- **Unbounded Tomita–von Neumann Polar Action on Resolvent Core:**
`T(R x) = U (|T|(1 + T⋆ T)⁻¹ x)` for every `x : H`. -/
theorem toFun_resolventR_eq_polar (T : ClosedDenselyDefinedOp H K) (x : H) :
    T.toFun ⟨T.resolventR x, T.resolventR_mem_dom x⟩ =
      T.polarPartialIsometry (T.modFactor x) := by
  rw [T.toFun_resolventR x]
  exact (congrArg (fun F => F x) T.polar_factorization).symm

theorem inner_polarOnRangeClosure_eq (T : ClosedDenselyDefinedOp H K)
    (u v : T.modRangeClosure) :
    ⟪T.polarOnRangeClosure u, T.polarOnRangeClosure v⟫_ℂ = ⟪u, v⟫_ℂ := by
  let L : T.modRangeClosure →ₗᵢ[ℂ] K :=
    ⟨T.polarOnRangeClosure.toLinearMap, T.norm_polarOnRangeClosure⟩
  exact L.inner_map_map u v

/-- **Initial Space Projection:** `U⋆ U = P_{closure (range |T| (1 + T⋆ T)⁻¹)}`. -/
theorem adjoint_polar_comp_polar (T : ClosedDenselyDefinedOp H K) :
    (ContinuousLinearMap.adjoint T.polarPartialIsometry).comp T.polarPartialIsometry =
      T.modRangeClosure.starProjection := by
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪T.polarOnRangeClosure (T.modRangeClosure.orthogonalProjectionOnto y),
      T.polarOnRangeClosure (T.modRangeClosure.orthogonalProjectionOnto x)⟫_ℂ =
    ⟪y, T.modRangeClosure.starProjection x⟫_ℂ
  rw [T.inner_polarOnRangeClosure_eq]
  change ⟪(T.modRangeClosure.starProjection y : H), (T.modRangeClosure.starProjection x : H)⟫_ℂ =
    ⟪y, T.modRangeClosure.starProjection x⟫_ℂ
  rw [Submodule.inner_starProjection_left_eq_right T.modRangeClosure y
    (T.modRangeClosure.starProjection x)]
  have hPP :
      T.modRangeClosure.starProjection (T.modRangeClosure.starProjection x) =
        T.modRangeClosure.starProjection x :=
    Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem T.modRangeClosure x)
  rw [hPP]

/-- **Partial Isometry Equation:** `U ∘ U⋆ ∘ U = U`. -/
theorem polar_isPartialIsometry (T : ClosedDenselyDefinedOp H K) :
    T.polarPartialIsometry.comp
        ((ContinuousLinearMap.adjoint T.polarPartialIsometry).comp T.polarPartialIsometry) =
      T.polarPartialIsometry := by
  rw [T.adjoint_polar_comp_polar]
  ext x
  change T.polarOnRangeClosure
      (T.modRangeClosure.orthogonalProjectionOnto (T.modRangeClosure.starProjection x)) =
    T.polarOnRangeClosure (T.modRangeClosure.orthogonalProjectionOnto x)
  have hEq :
      T.modRangeClosure.orthogonalProjectionOnto (T.modRangeClosure.starProjection x) =
        T.modRangeClosure.orthogonalProjectionOnto x := by
    ext
    change T.modRangeClosure.starProjection (T.modRangeClosure.starProjection x) =
      T.modRangeClosure.starProjection x
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem T.modRangeClosure x)
  rw [hEq]

end ClosedDenselyDefinedOp

end LinearGraphPolar

/-! ### 3. Conjugate Hilbert Space & Antilinear Tomita–Takesaki Polar Decomposition -/

section ConjugateHilbertAndTomita

/-- Conjugate complex Hilbert space `H̄` with identical norm/addition and conjugated scalar
action `c •_H̄ x = (conj c) •_H x` and inner product `⟪x, y⟫_H̄ = ⟪y, x⟫_H`. -/
@[ext]
structure ConjHilbert (H : Type u) where
  toConj : H

namespace ConjHilbert

variable {H : Type u}

section NormedAndInner

variable [NormedAddCommGroup H]

instance : NormedAddCommGroup (ConjHilbert H) where
  zero := ⟨0⟩
  add x y := ⟨x.toConj + y.toConj⟩
  neg x := ⟨-x.toConj⟩
  sub x y := ⟨x.toConj - y.toConj⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  nsmul n x := ⟨n • x.toConj⟩
  nsmul_zero x := by apply ConjHilbert.ext; exact zero_nsmul _
  nsmul_succ n x := by apply ConjHilbert.ext; exact succ_nsmul _ _
  zsmul n x := ⟨n • x.toConj⟩
  zsmul_zero' x := by apply ConjHilbert.ext; exact zero_zsmul _
  zsmul_succ' n x := by apply ConjHilbert.ext; exact SubNegMonoid.zsmul_succ' n x.toConj
  zsmul_neg' n x := by apply ConjHilbert.ext; exact SubNegMonoid.zsmul_neg' n x.toConj
  norm x := ‖x.toConj‖
  dist x y := dist x.toConj y.toConj
  dist_self x := dist_self x.toConj
  dist_comm x y := dist_comm x.toConj y.toConj
  dist_triangle x y z := dist_triangle x.toConj y.toConj z.toConj
  edist_dist x y := edist_dist x.toConj y.toConj
  eq_of_dist_eq_zero h := by
    ext
    exact eq_of_dist_eq_zero h
  dist_eq x y := by
    rw [dist_comm, dist_eq_norm, sub_eq_add_neg, add_comm]
    rfl

@[simp]
theorem zero_toConj : (0 : ConjHilbert H).toConj = 0 :=
  rfl

@[simp]
theorem add_toConj (x y : ConjHilbert H) : (x + y).toConj = x.toConj + y.toConj :=
  rfl

@[simp]
theorem neg_toConj (x : ConjHilbert H) : (-x).toConj = -x.toConj :=
  rfl

@[simp]
theorem sub_toConj (x y : ConjHilbert H) : (x - y).toConj = x.toConj - y.toConj :=
  rfl

@[simp]
theorem norm_def (x : ConjHilbert H) : ‖x‖ = ‖x.toConj‖ :=
  rfl

/-- Additive isometric equivalence `H ≃ᵢ ConjHilbert H`. -/
def isometryEquiv : H ≃ᵢ ConjHilbert H where
  toFun x := ⟨x⟩
  invFun x := x.toConj
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

@[simp]
theorem isometryEquiv_apply (x : H) : (isometryEquiv x).toConj = x :=
  rfl

@[simp]
theorem isometryEquiv_symm_apply (x : ConjHilbert H) : isometryEquiv.symm x = x.toConj :=
  rfl

theorem continuous_toConj : Continuous (toConj : ConjHilbert H → H) :=
  (isometryEquiv (H := H)).symm.continuous

theorem continuous_ofConj : Continuous (ConjHilbert.mk : H → ConjHilbert H) :=
  (isometryEquiv (H := H)).continuous

instance [CompleteSpace H] : CompleteSpace (ConjHilbert H) :=
  (isometryEquiv (H := H)).completeSpace_iff.mp inferInstance

variable [InnerProductSpace ℂ H]

instance : SMul ℂ (ConjHilbert H) := ⟨fun c x => ⟨(star c) • x.toConj⟩⟩
instance : Inner ℂ (ConjHilbert H) := ⟨fun x y => ⟪y.toConj, x.toConj⟫_ℂ⟩

@[simp]
theorem smul_def (c : ℂ) (x : ConjHilbert H) : (c • x).toConj = (star c) • x.toConj :=
  rfl

@[simp]
theorem inner_def (x y : ConjHilbert H) : ⟪x, y⟫_ℂ = ⟪y.toConj, x.toConj⟫_ℂ :=
  rfl

instance : NormedSpace ℂ (ConjHilbert H) where
  one_smul x := by ext; simp
  mul_smul c d x := by ext; simp [mul_smul]
  smul_zero c := by ext; simp
  smul_add c x y := by ext; simp [smul_add]
  add_smul c d x := by ext; simp [add_smul]
  zero_smul x := by ext; simp
  norm_smul_le c x := by
    simp only [norm_def, smul_def, norm_smul, norm_star]
    exact le_rfl

instance : InnerProductSpace ℂ (ConjHilbert H) where
  norm_sq_eq_re_inner x := by
    rw [norm_def, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.toConj]
    rfl
  conj_inner_symm x y := by
    simp [inner_conj_symm]
  add_left x y z := by
    simp [inner_add_right]
  smul_left x y r := by
    simp [inner_smul_right]

end NormedAndInner

end ConjHilbert

/-- A closed, densely defined antilinear operator `S : dom →ₛₗ[starRingEnd ℂ] H` on a complex
Hilbert space `H` (e.g. the Tomita–Takesaki operator `S₀(aΩ) = a⋆Ω` closure). -/
structure ClosedDenselyDefinedAntilinearOp (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Dense domain `D(S) ≤ H`. -/
  dom : Submodule ℂ H
  /-- Density of `D(S)` in `H`. -/
  dense_dom : Dense (dom : Set H)
  /-- Antilinear operator `S : D(S) →ₛₗ[starRingEnd ℂ] H`. -/
  toFun : dom →ₛₗ[starRingEnd ℂ] H
  /-- Closedness of the graph `{(x, S x)}` in `WithLp 2 (H × H)`. -/
  isClosed_graph :
    IsClosed {p : WithLp 2 (H × H) |
      ∃ hx : (WithLp.ofLp p).1 ∈ dom, toFun ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2}

namespace ClosedDenselyDefinedAntilinearOp

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Lift a closed densely defined antilinear operator `S` on `H` to a closed densely defined
`ℂ`-linear operator `H → ConjHilbert H`. -/
def toLinearConj (S : ClosedDenselyDefinedAntilinearOp H) :
    ClosedDenselyDefinedOp H (ConjHilbert H) where
  dom := S.dom
  dense_dom := S.dense_dom
  toFun :=
    { toFun := fun x => ⟨S.toFun x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  isClosed_graph := by
    let e : WithLp 2 (H × ConjHilbert H) ≃ₜ WithLp 2 (H × H) :=
      { toFun := fun p => WithLp.toLp 2 ((WithLp.ofLp p).1, (WithLp.ofLp p).2.toConj)
        invFun := fun p => WithLp.toLp 2 ((WithLp.ofLp p).1, ⟨(WithLp.ofLp p).2⟩)
        left_inv := fun p => rfl
        right_inv := fun p => rfl
        continuous_toFun := by
          have h1 : Continuous (fun p : WithLp 2 (H × ConjHilbert H) => (WithLp.ofLp p).1) :=
            (lpFst H (ConjHilbert H)).continuous
          have h2 : Continuous (fun p : WithLp 2 (H × ConjHilbert H) => (WithLp.ofLp p).2.toConj) :=
            ConjHilbert.continuous_toConj.comp (lpSnd H (ConjHilbert H)).continuous
          exact (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.continuous.comp (h1.prodMk h2)
        continuous_invFun := by
          have h1 : Continuous (fun p : WithLp 2 (H × H) => (WithLp.ofLp p).1) :=
            (lpFst H H).continuous
          have h2 : Continuous (fun p : WithLp 2 (H × H) => (⟨(WithLp.ofLp p).2⟩ : ConjHilbert H)) :=
            ConjHilbert.continuous_ofConj.comp (lpSnd H H).continuous
          exact (WithLp.prodContinuousLinearEquiv 2 ℂ H (ConjHilbert H)).symm.continuous.comp
            (h1.prodMk h2) }
    have hPre :
        {p : WithLp 2 (H × ConjHilbert H) |
          ∃ hx : (WithLp.ofLp p).1 ∈ S.dom,
            (⟨S.toFun ⟨(WithLp.ofLp p).1, hx⟩⟩ : ConjHilbert H) = (WithLp.ofLp p).2} =
          e ⁻¹' {p : WithLp 2 (H × H) |
            ∃ hx : (WithLp.ofLp p).1 ∈ S.dom, S.toFun ⟨(WithLp.ofLp p).1, hx⟩ = (WithLp.ofLp p).2} := by
      ext p
      simp [e, ConjHilbert.ext_iff]
    change IsClosed {p : WithLp 2 (H × ConjHilbert H) |
      ∃ hx : (WithLp.ofLp p).1 ∈ S.dom,
        (⟨S.toFun ⟨(WithLp.ofLp p).1, hx⟩⟩ : ConjHilbert H) = (WithLp.ofLp p).2}
    rw [hPre]
    exact S.isClosed_graph.preimage e.continuous

/-- Bounded modular resolvent `R = (1 + Δ)⁻¹ : H →L[ℂ] H`. -/
noncomputable def modularResolvent (S : ClosedDenselyDefinedAntilinearOp H) : H →L[ℂ] H :=
  S.toLinearConj.resolventR

/-- Bounded modular half-operator `Δ^{1/2}(1 + Δ)⁻¹ : H →L[ℂ] H`. -/
noncomputable def modularHalfBounded (S : ClosedDenselyDefinedAntilinearOp H) : H →L[ℂ] H :=
  S.toLinearConj.modFactor

/-- Tomita–Takesaki antilinear modular conjugation `J : H →L⋆[ℂ] H`. -/
noncomputable def modularConjugation (S : ClosedDenselyDefinedAntilinearOp H) :
    H →L⋆[ℂ] H where
  toLinearMap :=
    { toFun := fun x => (S.toLinearConj.polarPartialIsometry x).toConj
      map_add' := fun x y => by simp
      map_smul' := fun c x => by
        rw [map_smul]
        rfl }
  cont := ConjHilbert.continuous_toConj.comp
    S.toLinearConj.polarPartialIsometry.continuous

theorem modularResolvent_mem_dom (S : ClosedDenselyDefinedAntilinearOp H) (x : H) :
    S.modularResolvent x ∈ S.dom :=
  S.toLinearConj.resolventR_mem_dom x

theorem modularResolvent_isSelfAdjoint (S : ClosedDenselyDefinedAntilinearOp H) :
    IsSelfAdjoint S.modularResolvent :=
  S.toLinearConj.resolventR_isSelfAdjoint

theorem modularResolvent_nonneg (S : ClosedDenselyDefinedAntilinearOp H) :
    0 ≤ S.modularResolvent :=
  S.toLinearConj.resolventR_nonneg

theorem modularResolvent_le_one (S : ClosedDenselyDefinedAntilinearOp H) :
    S.modularResolvent ≤ 1 :=
  S.toLinearConj.resolventR_le_one

theorem modularResolvent_injective (S : ClosedDenselyDefinedAntilinearOp H) :
    Function.Injective S.modularResolvent :=
  S.toLinearConj.resolventR_injective

/-- **Tomita–Takesaki Bounded Polar Decomposition:**
`S ((1 + Δ)⁻¹ x) = J (Δ^{1/2} (1 + Δ)⁻¹ x)` for all `x : H`. -/
theorem toFun_modularResolvent_eq_conjugation_half (S : ClosedDenselyDefinedAntilinearOp H)
    (x : H) :
    S.toFun ⟨S.modularResolvent x, S.modularResolvent_mem_dom x⟩ =
      S.modularConjugation (S.modularHalfBounded x) :=
  congrArg ConjHilbert.toConj (S.toLinearConj.toFun_resolventR_eq_polar x)

/-- **Anti-Isometry Property of Modular Conjugation:**
On `closure (range (Δ^{1/2} (1 + Δ)⁻¹))`, `⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ`. -/
theorem modularConjugation_antiisometry (S : ClosedDenselyDefinedAntilinearOp H)
    {u v : H}
    (hu : u ∈ (LinearMap.range S.modularHalfBounded.toLinearMap).topologicalClosure)
    (hv : v ∈ (LinearMap.range S.modularHalfBounded.toLinearMap).topologicalClosure) :
    ⟪S.modularConjugation u, S.modularConjugation v⟫_ℂ = ⟪v, u⟫_ℂ := by
  have hu' : u ∈ S.toLinearConj.modRangeClosure := hu
  have hv' : v ∈ S.toLinearConj.modRangeClosure := hv
  have hProjU : S.toLinearConj.modRangeClosure.starProjection u = u :=
    Submodule.starProjection_eq_self_iff.mpr hu'
  have hProjV : S.toLinearConj.modRangeClosure.starProjection v = v :=
    Submodule.starProjection_eq_self_iff.mpr hv'
  have hInner := S.toLinearConj.inner_polarOnRangeClosure_eq
    (S.toLinearConj.modRangeClosure.orthogonalProjectionOnto v)
    (S.toLinearConj.modRangeClosure.orthogonalProjectionOnto u)
  change ⟪S.toLinearConj.polarPartialIsometry v, S.toLinearConj.polarPartialIsometry u⟫_ℂ =
    ⟪S.toLinearConj.modRangeClosure.orthogonalProjectionOnto v,
      S.toLinearConj.modRangeClosure.orthogonalProjectionOnto u⟫_ℂ at hInner
  have hL :
      ⟪S.toLinearConj.polarPartialIsometry v, S.toLinearConj.polarPartialIsometry u⟫_ℂ =
        ⟪S.modularConjugation u, S.modularConjugation v⟫_ℂ := rfl
  have hR :
      ⟪S.toLinearConj.modRangeClosure.orthogonalProjectionOnto v,
        S.toLinearConj.modRangeClosure.orthogonalProjectionOnto u⟫_ℂ = ⟪v, u⟫_ℂ := by
    change ⟪(S.toLinearConj.modRangeClosure.starProjection v : H),
      (S.toLinearConj.modRangeClosure.starProjection u : H)⟫_ℂ = ⟪v, u⟫_ℂ
    rw [hProjU, hProjV]
  rw [← hL, hInner, hR]

end ClosedDenselyDefinedAntilinearOp

end ConjugateHilbertAndTomita

end InfoGeometry.Analysis.TomitaGraphPolar
