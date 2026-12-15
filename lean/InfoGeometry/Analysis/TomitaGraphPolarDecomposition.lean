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

/-! ### Full-Domain Graph Parametrization `dom(T) = range(R^{1/2})` & Intertwining Laws -/

/-- Bounded square root `R^{1/2} = (1 + T⋆ T)^{-1/2}` defined via bounded CFC. -/
noncomputable def sqrtR (T : ClosedDenselyDefinedOp H K) : H →L[ℂ] H :=
  cfc Real.sqrt T.resolventR

/-- Bounded complementary square root `(1 - R)^{1/2} = (T⋆ T (1 + T⋆ T)^{-1})^{1/2}`. -/
noncomputable def sqrtOneSubR (T : ClosedDenselyDefinedOp H K) : H →L[ℂ] H :=
  cfc (fun r : ℝ => Real.sqrt (1 - r)) T.resolventR

theorem sqrtR_isSelfAdjoint (T : ClosedDenselyDefinedOp H K) :
    IsSelfAdjoint T.sqrtR :=
  cfc_predicate Real.sqrt T.resolventR

theorem sqrtOneSubR_isSelfAdjoint (T : ClosedDenselyDefinedOp H K) :
    IsSelfAdjoint T.sqrtOneSubR :=
  cfc_predicate (fun r : ℝ => Real.sqrt (1 - r)) T.resolventR

theorem sqrtR_nonneg (T : ClosedDenselyDefinedOp H K) : 0 ≤ T.sqrtR :=
  cfc_nonneg fun r _ => Real.sqrt_nonneg r

theorem sqrtOneSubR_nonneg (T : ClosedDenselyDefinedOp H K) : 0 ≤ T.sqrtOneSubR :=
  cfc_nonneg fun r _ => Real.sqrt_nonneg (1 - r)

theorem modFactor_nonneg (T : ClosedDenselyDefinedOp H K) : 0 ≤ T.modFactor :=
  cfc_nonneg fun r _ => Real.sqrt_nonneg (r * (1 - r))

theorem sqrtR_mul_self (T : ClosedDenselyDefinedOp H K) :
    T.sqrtR * T.sqrtR = T.resolventR := by
  unfold sqrtR
  have hCont : ContinuousOn Real.sqrt (spectrum ℝ T.resolventR) :=
    continuous_id.sqrt.continuousOn
  have hSA : IsSelfAdjoint T.resolventR := T.resolventR_isSelfAdjoint
  rw [← cfc_mul Real.sqrt Real.sqrt T.resolventR hCont hCont]
  have hEqOn :
      (spectrum ℝ T.resolventR).EqOn (fun r => Real.sqrt r * Real.sqrt r) (fun r => r) := by
    intro r hr
    exact Real.mul_self_sqrt (T.spectrum_resolventR_subset_Icc hr).1
  rw [cfc_congr hEqOn, cfc_id' ℝ T.resolventR]

theorem sqrtOneSubR_mul_self (T : ClosedDenselyDefinedOp H K) :
    T.sqrtOneSubR * T.sqrtOneSubR = 1 - T.resolventR := by
  unfold sqrtOneSubR
  have hCont : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ T.resolventR) :=
    (continuous_const.sub continuous_id).sqrt.continuousOn
  have hSA : IsSelfAdjoint T.resolventR := T.resolventR_isSelfAdjoint
  rw [← cfc_mul (fun r => Real.sqrt (1 - r)) (fun r => Real.sqrt (1 - r)) T.resolventR hCont hCont]
  have hEqOn :
      (spectrum ℝ T.resolventR).EqOn
        (fun r => Real.sqrt (1 - r) * Real.sqrt (1 - r)) (fun r => 1 - r) := by
    intro r hr
    exact Real.mul_self_sqrt (sub_nonneg.mpr (T.spectrum_resolventR_subset_Icc hr).2)
  rw [cfc_congr hEqOn,
    cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) T.resolventR continuousOn_const
      continuous_id.continuousOn,
    cfc_const_one ℝ T.resolventR, cfc_id' ℝ T.resolventR]

theorem sqrtR_mul_sqrtOneSubR (T : ClosedDenselyDefinedOp H K) :
    T.sqrtR * T.sqrtOneSubR = T.modFactor := by
  unfold sqrtR sqrtOneSubR modFactor
  have hC1 : ContinuousOn Real.sqrt (spectrum ℝ T.resolventR) := continuous_id.sqrt.continuousOn
  have hC2 : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ T.resolventR) :=
    (continuous_const.sub continuous_id).sqrt.continuousOn
  have hSA : IsSelfAdjoint T.resolventR := T.resolventR_isSelfAdjoint
  rw [← cfc_mul Real.sqrt (fun r => Real.sqrt (1 - r)) T.resolventR hC1 hC2]
  refine cfc_congr fun r hr => ?_
  exact (Real.sqrt_mul (T.spectrum_resolventR_subset_Icc hr).1 (1 - r)).symm

theorem sqrtOneSubR_mul_sqrtR (T : ClosedDenselyDefinedOp H K) :
    T.sqrtOneSubR * T.sqrtR = T.modFactor := by
  unfold sqrtR sqrtOneSubR modFactor
  have hC1 : ContinuousOn Real.sqrt (spectrum ℝ T.resolventR) := continuous_id.sqrt.continuousOn
  have hC2 : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ T.resolventR) :=
    (continuous_const.sub continuous_id).sqrt.continuousOn
  have hSA : IsSelfAdjoint T.resolventR := T.resolventR_isSelfAdjoint
  rw [← cfc_mul (fun r => Real.sqrt (1 - r)) Real.sqrt T.resolventR hC2 hC1]
  refine cfc_congr fun r hr => ?_
  rw [mul_comm (Real.sqrt (1 - r))]
  exact (Real.sqrt_mul (T.spectrum_resolventR_subset_Icc hr).1 (1 - r)).symm

theorem modFactor_comm_one_sub_resolventR (T : ClosedDenselyDefinedOp H K) :
    T.modFactor * (1 - T.resolventR) = (1 - T.resolventR) * T.modFactor := by
  calc
    T.modFactor * (1 - T.resolventR)
        = (T.sqrtR * T.sqrtOneSubR) * (T.sqrtOneSubR * T.sqrtOneSubR) := by
          rw [T.sqrtR_mul_sqrtOneSubR, T.sqrtOneSubR_mul_self]
    _ = (T.sqrtOneSubR * T.sqrtOneSubR) * (T.sqrtR * T.sqrtOneSubR) := by
          have hComm : T.sqrtOneSubR * T.sqrtR = T.sqrtR * T.sqrtOneSubR := by
            rw [T.sqrtOneSubR_mul_sqrtR, T.sqrtR_mul_sqrtOneSubR]
          calc
            (T.sqrtR * T.sqrtOneSubR) * (T.sqrtOneSubR * T.sqrtOneSubR)
                = (T.sqrtOneSubR * T.sqrtR) * (T.sqrtOneSubR * T.sqrtOneSubR) := by rw [hComm]
            _ = T.sqrtOneSubR * (T.sqrtR * T.sqrtOneSubR) * T.sqrtOneSubR := by
                simp only [mul_assoc]
            _ = T.sqrtOneSubR * (T.sqrtOneSubR * T.sqrtR) * T.sqrtOneSubR := by rw [hComm]
            _ = (T.sqrtOneSubR * T.sqrtOneSubR) * (T.sqrtR * T.sqrtOneSubR) := by
                simp only [mul_assoc]
    _ = (1 - T.resolventR) * T.modFactor := by
          rw [T.sqrtR_mul_sqrtOneSubR, T.sqrtOneSubR_mul_self]

theorem sqrtR_injective (T : ClosedDenselyDefinedOp H K) :
    Function.Injective T.sqrtR := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hRx : T.resolventR x = 0 := by
    rw [← T.sqrtR_mul_self]
    change T.sqrtR (T.sqrtR x) = 0
    rw [hx, map_zero]
  exact (injective_iff_map_eq_zero _).mp T.resolventR_injective x hRx

theorem modFactor_eq_zero_iff_sqrtOneSubR_eq_zero (T : ClosedDenselyDefinedOp H K) (x : H) :
    T.modFactor x = 0 ↔ T.sqrtOneSubR x = 0 := by
  constructor
  · intro hx
    rw [← T.sqrtR_mul_sqrtOneSubR] at hx
    change T.sqrtR (T.sqrtOneSubR x) = 0 at hx
    exact (injective_iff_map_eq_zero _).mp T.sqrtR_injective (T.sqrtOneSubR x) hx
  · intro hx
    rw [← T.sqrtR_mul_sqrtOneSubR]
    change T.sqrtR (T.sqrtOneSubR x) = 0
    rw [hx, map_zero]

theorem sqrtOneSubR_mem_modRangeClosure (T : ClosedDenselyDefinedOp H K) (x : H) :
    T.sqrtOneSubR x ∈ T.modRangeClosure := by
  rw [← Submodule.orthogonal_orthogonal T.modRangeClosure]
  intro y hy
  have hModY : T.modFactor y = 0 := by
    have hMem : T.modFactor (T.modFactor y) ∈ T.modRangeClosure :=
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ (T.modFactor y))
    have hInn0 : ⟪T.modFactor (T.modFactor y), y⟫_ℂ = 0 := hy _ hMem
    have hAdj : ContinuousLinearMap.adjoint T.modFactor = T.modFactor := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact T.modFactor_isSelfAdjoint.star_eq
    have hNorm0 : ⟪T.modFactor y, T.modFactor y⟫_ℂ = 0 := by
      calc
        ⟪T.modFactor y, T.modFactor y⟫_ℂ
            = ⟪T.modFactor y, ContinuousLinearMap.adjoint T.modFactor y⟫_ℂ := by rw [hAdj]
        _ = ⟪T.modFactor (T.modFactor y), y⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right T.modFactor (T.modFactor y) y
        _ = 0 := hInn0
    exact inner_self_eq_zero.mp hNorm0
  have hSubY : T.sqrtOneSubR y = 0 :=
    (T.modFactor_eq_zero_iff_sqrtOneSubR_eq_zero y).mp hModY
  have hAdjSub : ContinuousLinearMap.adjoint T.sqrtOneSubR = T.sqrtOneSubR := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact T.sqrtOneSubR_isSelfAdjoint.star_eq
  calc
    ⟪y, T.sqrtOneSubR x⟫_ℂ
        = ⟪y, ContinuousLinearMap.adjoint T.sqrtOneSubR x⟫_ℂ := by rw [hAdjSub]
    _ = ⟪T.sqrtOneSubR y, x⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right T.sqrtOneSubR y x
    _ = 0 := by rw [hSubY, inner_zero_left]

theorem adjoint_polar_comp_polar_sqrtOneSubR (T : ClosedDenselyDefinedOp H K) (x : H) :
    (ContinuousLinearMap.adjoint T.polarPartialIsometry)
        (T.polarPartialIsometry (T.sqrtOneSubR x)) =
      T.sqrtOneSubR x := by
  have h1 := congrArg (fun F => F (T.sqrtOneSubR x)) T.adjoint_polar_comp_polar
  change (ContinuousLinearMap.adjoint T.polarPartialIsometry)
      (T.polarPartialIsometry (T.sqrtOneSubR x)) =
    T.modRangeClosure.starProjection (T.sqrtOneSubR x) at h1
  rw [h1]
  exact Submodule.starProjection_eq_self_iff.mpr (T.sqrtOneSubR_mem_modRangeClosure x)

/-- `(2, 1)` Peirce block equation for `P_Γ(T)² = P_Γ(T)`: `B R + Q B = B`. -/
theorem boundedOpB_comp_resolventR_add_rangeProjQ_comp_boundedOpB
    (T : ClosedDenselyDefinedOp H K) :
    T.boundedOpB.comp T.resolventR + T.rangeProjQ.comp T.boundedOpB = T.boundedOpB := by
  have hIdem : T.graphProj.comp T.graphProj = T.graphProj :=
    (isStarProjection_starProjection (U := T.graph)).isIdempotentElem.eq
  have hSplit : (lpInl H K).comp (lpFst H K) + (lpInr H K).comp (lpSnd H K) = 1 :=
    lpInl_comp_lpFst_add_lpInr_comp_lpSnd H K
  calc
    T.boundedOpB.comp T.resolventR + T.rangeProjQ.comp T.boundedOpB
        = (lpSnd H K).comp (T.graphProj.comp (((lpInl H K).comp (lpFst H K) +
            (lpInr H K).comp (lpSnd H K)).comp (T.graphProj.comp (lpInl H K)))) := by
          ext x
          simp only [boundedOpB, resolventR, rangeProjQ, add_apply, ContinuousLinearMap.comp_apply,
            map_add]
    _ = (lpSnd H K).comp (T.graphProj.comp
          ((ContinuousLinearMap.id ℂ (WithLp 2 (H × K))).comp (T.graphProj.comp (lpInl H K)))) := by
          rw [hSplit]
          rfl
    _ = (lpSnd H K).comp ((T.graphProj.comp T.graphProj).comp (lpInl H K)) := by
          simp only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
    _ = T.boundedOpB := by
          rw [hIdem]
          rfl

/-- `Q B = B (1 - R)`. -/
theorem rangeProjQ_comp_boundedOpB (T : ClosedDenselyDefinedOp H K) :
    T.rangeProjQ.comp T.boundedOpB = T.boundedOpB.comp (1 - T.resolventR) := by
  have h := T.boundedOpB_comp_resolventR_add_rangeProjQ_comp_boundedOpB
  calc
    T.rangeProjQ.comp T.boundedOpB
        = T.boundedOpB - T.boundedOpB.comp T.resolventR := eq_sub_of_add_eq' h
    _ = T.boundedOpB.comp (1 - T.resolventR) := by
          ext x
          simp [sub_apply]

/-- Intertwining `Q V = V (1 - R)` on all of `H`. -/
theorem rangeProjQ_comp_polar (T : ClosedDenselyDefinedOp H K) :
    T.rangeProjQ.comp T.polarPartialIsometry =
      T.polarPartialIsometry.comp (1 - T.resolventR) := by
  have hOnRange : ∀ x : H,
      T.rangeProjQ (T.polarPartialIsometry (T.modFactor x)) =
        T.polarPartialIsometry ((1 - T.resolventR) (T.modFactor x)) := by
    intro x
    have hVMod : T.polarPartialIsometry (T.modFactor x) = T.boundedOpB x :=
      congrArg (fun F => F x) T.polar_factorization
    have hQB := congrArg (fun F => F x) T.rangeProjQ_comp_boundedOpB
    change T.rangeProjQ (T.boundedOpB x) = T.boundedOpB ((1 - T.resolventR) x) at hQB
    have hVMod2 : T.polarPartialIsometry (T.modFactor ((1 - T.resolventR) x)) =
        T.boundedOpB ((1 - T.resolventR) x) :=
      congrArg (fun F => F ((1 - T.resolventR) x)) T.polar_factorization
    have hComm : (1 - T.resolventR) (T.modFactor x) = T.modFactor ((1 - T.resolventR) x) :=
      (congrArg (fun F => F x) T.modFactor_comm_one_sub_resolventR).symm
    rw [hVMod, hQB, ← hVMod2, hComm]
  have hOnClosure : ∀ u : H, u ∈ T.modRangeClosure →
      T.rangeProjQ (T.polarPartialIsometry u) = T.polarPartialIsometry ((1 - T.resolventR) u) := by
    intro u hu
    have hSub : (LinearMap.range T.modFactor.toLinearMap : Set H) ⊆
        {z : H | T.rangeProjQ (T.polarPartialIsometry z) =
          T.polarPartialIsometry ((1 - T.resolventR) z)} := by
      rintro _ ⟨x, rfl⟩
      exact hOnRange x
    exact closure_minimal hSub
      (isClosed_eq (T.rangeProjQ.continuous.comp T.polarPartialIsometry.continuous)
        (T.polarPartialIsometry.continuous.comp (1 - T.resolventR).continuous))
      hu
  have hOnOrtho : ∀ w : H, w ∈ T.modRangeClosureᗮ →
      T.rangeProjQ (T.polarPartialIsometry w) = T.polarPartialIsometry ((1 - T.resolventR) w) := by
    intro w hw
    have hProj0 : T.modRangeClosure.starProjection w = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff T.modRangeClosure).mpr hw
    have hVw0 : T.polarPartialIsometry w = 0 := by
      change T.polarOnRangeClosure (T.modRangeClosure.orthogonalProjectionOnto w) = 0
      have hO : T.modRangeClosure.orthogonalProjectionOnto w = 0 := by
        ext
        exact hProj0
      rw [hO, map_zero]
    have hOneSub0 : (1 - T.resolventR) w = 0 := by
      have hIn2 : T.sqrtOneSubR (T.sqrtOneSubR w) ∈ T.modRangeClosure :=
        T.sqrtOneSubR_mem_modRangeClosure (T.sqrtOneSubR w)
      have hAdjSub : ContinuousLinearMap.adjoint T.sqrtOneSubR = T.sqrtOneSubR := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact T.sqrtOneSubR_isSelfAdjoint.star_eq
      have hNorm0 : ⟪T.sqrtOneSubR w, T.sqrtOneSubR w⟫_ℂ = 0 := by
        calc
          ⟪T.sqrtOneSubR w, T.sqrtOneSubR w⟫_ℂ
              = ⟪T.sqrtOneSubR w, ContinuousLinearMap.adjoint T.sqrtOneSubR w⟫_ℂ := by rw [hAdjSub]
          _ = ⟪T.sqrtOneSubR (T.sqrtOneSubR w), w⟫_ℂ :=
                ContinuousLinearMap.adjoint_inner_right T.sqrtOneSubR (T.sqrtOneSubR w) w
          _ = 0 := hw _ hIn2
      have hSubW : T.sqrtOneSubR w = 0 := inner_self_eq_zero.mp hNorm0
      rw [← T.sqrtOneSubR_mul_self]
      change T.sqrtOneSubR (T.sqrtOneSubR w) = 0
      rw [hSubW, map_zero]
    rw [hVw0, hOneSub0, map_zero, map_zero]
  ext z
  have hz : z = T.modRangeClosure.starProjection z + (z - T.modRangeClosure.starProjection z) :=
    (add_sub_cancel _ _).symm
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hz, map_add, map_add]
  conv_rhs => rw [hz, map_add, map_add]
  rw [hOnClosure _ (Submodule.starProjection_apply_mem T.modRangeClosure z),
    hOnOrtho _ (Submodule.sub_starProjection_mem_orthogonal z)]

theorem rangeProjQ_eq_zero_of_adjoint_boundedOpB_eq_zero (T : ClosedDenselyDefinedOp H K)
    {y : K} (hy : ContinuousLinearMap.adjoint T.boundedOpB y = 0) :
    T.rangeProjQ y = 0 := by
  have hMem : T.graphProj (lpInr H K y) ∈ T.graph :=
    Submodule.starProjection_apply_mem T.graph (lpInr H K y)
  have hFst0 : (WithLp.ofLp (T.graphProj (lpInr H K y))).1 = 0 := by
    change T.offDiagU y = 0
    rw [T.offDiagU_eq_adjoint_boundedOpB]
    exact hy
  rcases hMem with ⟨hx, hEq⟩
  have hSub0 : (⟨(WithLp.ofLp (T.graphProj (lpInr H K y))).1, hx⟩ : T.dom) = 0 := by
    ext
    exact hFst0
  change (WithLp.ofLp (T.graphProj (lpInr H K y))).2 = 0
  rw [← hEq, hSub0, map_zero]

theorem adjoint_boundedOpB_eq_modFactor_comp_adjoint_polar (T : ClosedDenselyDefinedOp H K) :
    ContinuousLinearMap.adjoint T.boundedOpB =
      T.modFactor.comp (ContinuousLinearMap.adjoint T.polarPartialIsometry) := by
  have hAdjMod : ContinuousLinearMap.adjoint T.modFactor = T.modFactor := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact T.modFactor_isSelfAdjoint.star_eq
  calc
    ContinuousLinearMap.adjoint T.boundedOpB
        = ContinuousLinearMap.adjoint (T.polarPartialIsometry.comp T.modFactor) := by
          rw [T.polar_factorization]
    _ = (ContinuousLinearMap.adjoint T.modFactor).comp
          (ContinuousLinearMap.adjoint T.polarPartialIsometry) :=
          ContinuousLinearMap.adjoint_comp _ _
    _ = T.modFactor.comp (ContinuousLinearMap.adjoint T.polarPartialIsometry) := by
          rw [hAdjMod]

/-- Operator block identity `V (1 - R) V⋆ = Q`. -/
theorem polar_comp_one_sub_resolventR_comp_adjoint_polar (T : ClosedDenselyDefinedOp H K) :
    T.polarPartialIsometry.comp
        ((1 - T.resolventR).comp (ContinuousLinearMap.adjoint T.polarPartialIsometry)) =
      T.rangeProjQ := by
  rw [← ContinuousLinearMap.comp_assoc, ← T.rangeProjQ_comp_polar, ContinuousLinearMap.comp_assoc]
  ext y
  have hDiffKer :
      ContinuousLinearMap.adjoint T.boundedOpB
          (y - T.polarPartialIsometry ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y)) = 0 := by
    have hAdjIsom :
        (ContinuousLinearMap.adjoint T.polarPartialIsometry).comp
            (T.polarPartialIsometry.comp (ContinuousLinearMap.adjoint T.polarPartialIsometry)) =
          ContinuousLinearMap.adjoint T.polarPartialIsometry := by
      have h := congrArg ContinuousLinearMap.adjoint T.polar_isPartialIsometry
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] at h
      exact h
    rw [T.adjoint_boundedOpB_eq_modFactor_comp_adjoint_polar, ContinuousLinearMap.comp_apply,
      map_sub]
    have hV :
        (ContinuousLinearMap.adjoint T.polarPartialIsometry)
            (T.polarPartialIsometry ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y)) =
          (ContinuousLinearMap.adjoint T.polarPartialIsometry) y :=
      congrArg (fun F => F y) hAdjIsom
    rw [hV, sub_self, map_zero]
  have hQ0 := T.rangeProjQ_eq_zero_of_adjoint_boundedOpB_eq_zero hDiffKer
  rw [map_sub, sub_eq_zero] at hQ0
  exact hQ0.symm

/-- Every `ξ : H` gives `R^{1/2} ξ ∈ D(T)` with `T (R^{1/2} ξ) = V ((1 - R)^{1/2} ξ)`. -/
theorem sqrtR_mem_dom_and_toFun (T : ClosedDenselyDefinedOp H K) (ξ : H) :
    ∃ hx : T.sqrtR ξ ∈ T.dom,
      T.toFun ⟨T.sqrtR ξ, hx⟩ = T.polarPartialIsometry (T.sqrtOneSubR ξ) := by
  let p : WithLp 2 (H × K) := WithLp.toLp 2 (T.sqrtR ξ, T.polarPartialIsometry (T.sqrtOneSubR ξ))
  have hProj : T.graphProj p = p := by
    have hpDecomp :
        p = lpInl H K (T.sqrtR ξ) + lpInr H K (T.polarPartialIsometry (T.sqrtOneSubR ξ)) :=
      prodL2_ext (by simp [p]) (by simp [p])
    have hSplit : (lpInl H K).comp (lpFst H K) + (lpInr H K).comp (lpSnd H K) = 1 :=
      lpInl_comp_lpFst_add_lpInr_comp_lpSnd H K
    have hTop : lpFst H K (T.graphProj p) = T.sqrtR ξ := by
      calc
        lpFst H K (T.graphProj p)
            = T.resolventR (T.sqrtR ξ) +
                T.offDiagU (T.polarPartialIsometry (T.sqrtOneSubR ξ)) := by
              rw [hpDecomp, map_add, map_add]
              rfl
        _ = (T.resolventR * T.sqrtR) ξ +
              T.modFactor
                ((ContinuousLinearMap.adjoint T.polarPartialIsometry)
                  (T.polarPartialIsometry (T.sqrtOneSubR ξ))) := by
              rw [T.offDiagU_eq_adjoint_boundedOpB,
                T.adjoint_boundedOpB_eq_modFactor_comp_adjoint_polar]
              rfl
        _ = (T.sqrtR * T.sqrtR * T.sqrtR) ξ + T.modFactor (T.sqrtOneSubR ξ) := by
              rw [T.adjoint_polar_comp_polar_sqrtOneSubR, T.sqrtR_mul_self]
        _ = (T.sqrtR * T.sqrtR * T.sqrtR) ξ + (T.sqrtR * T.sqrtOneSubR * T.sqrtOneSubR) ξ := by
              rw [← T.sqrtR_mul_sqrtOneSubR]
              rfl
        _ = T.sqrtR ((T.sqrtR * T.sqrtR + T.sqrtOneSubR * T.sqrtOneSubR) ξ) := by
              simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add]
        _ = T.sqrtR ξ := by
              rw [T.sqrtR_mul_self, T.sqrtOneSubR_mul_self, add_sub_cancel]
              rfl
    have hBot : lpSnd H K (T.graphProj p) = T.polarPartialIsometry (T.sqrtOneSubR ξ) := by
      calc
        lpSnd H K (T.graphProj p)
            = T.boundedOpB (T.sqrtR ξ) +
                T.rangeProjQ (T.polarPartialIsometry (T.sqrtOneSubR ξ)) := by
              rw [hpDecomp, map_add, map_add]
              rfl
        _ = T.polarPartialIsometry (T.modFactor (T.sqrtR ξ)) +
              T.polarPartialIsometry ((1 - T.resolventR) (T.sqrtOneSubR ξ)) := by
              have h1 := congrArg (fun F => F (T.sqrtR ξ)) T.polar_factorization
              have h2 := congrArg (fun F => F (T.sqrtOneSubR ξ)) T.rangeProjQ_comp_polar
              rw [← h1]
              exact congrArg (T.polarPartialIsometry (T.modFactor (T.sqrtR ξ)) + ·) h2
        _ = T.polarPartialIsometry
              ((T.sqrtOneSubR * T.sqrtR * T.sqrtR + T.sqrtOneSubR * T.sqrtOneSubR * T.sqrtOneSubR) ξ) := by
              rw [← T.sqrtOneSubR_mul_sqrtR, ← map_add]
              congr 1
              rw [T.sqrtOneSubR_mul_self]
              simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, add_apply]
        _ = T.polarPartialIsometry
              (T.sqrtOneSubR ((T.sqrtR * T.sqrtR + T.sqrtOneSubR * T.sqrtOneSubR) ξ)) := by
              congr 1
              simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_add]
        _ = T.polarPartialIsometry (T.sqrtOneSubR ξ) := by
              rw [T.sqrtR_mul_self, T.sqrtOneSubR_mul_self, add_sub_cancel]
              rfl
    exact prodL2_ext hTop hBot
  have hpMem : p ∈ T.graph := by
    rw [← hProj]
    exact Submodule.starProjection_apply_mem T.graph p
  exact hpMem

theorem sqrtR_mem_dom (T : ClosedDenselyDefinedOp H K) (ξ : H) :
    T.sqrtR ξ ∈ T.dom :=
  (T.sqrtR_mem_dom_and_toFun ξ).1

/-- Full-domain action of `T` on `R^{1/2} ξ`: `T (R^{1/2} ξ) = V ((1 - R)^{1/2} ξ)`. -/
theorem toFun_sqrtR_eq_polar_sqrtOneSubR (T : ClosedDenselyDefinedOp H K) (ξ : H) :
    T.toFun ⟨T.sqrtR ξ, T.sqrtR_mem_dom ξ⟩ =
      T.polarPartialIsometry (T.sqrtOneSubR ξ) :=
  (T.sqrtR_mem_dom_and_toFun ξ).2

/-- Exact domain identification `D(T) = range (R^{1/2})`, where `R = (1 + T⋆ T)⁻¹`. -/
theorem dom_eq_range_sqrtR (T : ClosedDenselyDefinedOp H K) :
    T.dom = LinearMap.range T.sqrtR.toLinearMap := by
  ext x
  constructor
  · intro hx
    let y : K := T.toFun ⟨x, hx⟩
    let p : WithLp 2 (H × K) := WithLp.toLp 2 (x, y)
    have hp : p ∈ T.graph := ⟨hx, rfl⟩
    have hProj : T.graphProj p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hxEq : T.resolventR x + T.offDiagU y = x := by
      have hFst : lpFst H K (T.graphProj p) = lpFst H K p := congrArg (lpFst H K) hProj
      have hpDec : p = lpInl H K x + lpInr H K y := prodL2_ext (by simp [p]) (by simp [p])
      rw [hpDec, map_add, map_add] at hFst
      change T.resolventR x + T.offDiagU y =
        (lpFst H K) ((lpInl H K) x) + (lpFst H K) ((lpInr H K) y) at hFst
      simpa only [lpFst_apply, lpInl_apply, lpInr_apply, add_zero] using hFst
    let ξ : H := T.sqrtR x + T.sqrtOneSubR ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y)
    refine ⟨ξ, ?_⟩
    change T.sqrtR ξ = x
    calc
      T.sqrtR ξ
          = T.sqrtR (T.sqrtR x) +
              T.sqrtR (T.sqrtOneSubR ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y)) := by
            simp [ξ, map_add]
      _ = T.resolventR x + T.modFactor ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y) := by
            have h1 : T.sqrtR (T.sqrtR x) = T.resolventR x :=
              congrArg (fun F => F x) T.sqrtR_mul_self
            have h2 :
                T.sqrtR (T.sqrtOneSubR ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y)) =
                  T.modFactor ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y) :=
              congrArg (fun F => F ((ContinuousLinearMap.adjoint T.polarPartialIsometry) y))
                T.sqrtR_mul_sqrtOneSubR
            rw [h1, h2]
      _ = T.resolventR x + T.offDiagU y := by
            rw [T.offDiagU_eq_adjoint_boundedOpB,
              T.adjoint_boundedOpB_eq_modFactor_comp_adjoint_polar]
            rfl
      _ = x := hxEq
  · rintro ⟨ξ, rfl⟩
    exact T.sqrtR_mem_dom ξ

/-- Complete closed-graph parametrization:
`p ∈ Γ(T) ↔ ∃ ξ : H, p = (R^{1/2} ξ, V (1 - R)^{1/2} ξ)`. -/
theorem mem_graph_iff_exists_sqrtR (T : ClosedDenselyDefinedOp H K) (p : WithLp 2 (H × K)) :
    p ∈ T.graph ↔
      ∃ ξ : H, p = WithLp.toLp 2 (T.sqrtR ξ, T.polarPartialIsometry (T.sqrtOneSubR ξ)) := by
  constructor
  · intro hp
    rcases hp with ⟨hx, hEq⟩
    have hxRange : (WithLp.ofLp p).1 ∈ LinearMap.range T.sqrtR.toLinearMap := by
      rw [← T.dom_eq_range_sqrtR]
      exact hx
    rcases hxRange with ⟨ξ, hξ⟩
    refine ⟨ξ, ?_⟩
    have hFun : T.polarPartialIsometry (T.sqrtOneSubR ξ) = (WithLp.ofLp p).2 := by
      rw [← T.toFun_sqrtR_eq_polar_sqrtOneSubR ξ]
      have hSub : (⟨T.sqrtR ξ, T.sqrtR_mem_dom ξ⟩ : T.dom) = ⟨(WithLp.ofLp p).1, hx⟩ := by
        ext; exact hξ
      rw [hSub, hEq]
    exact prodL2_ext hξ.symm hFun.symm
  · rintro ⟨ξ, rfl⟩
    exact T.sqrtR_mem_dom_and_toFun ξ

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

/-! ### Involutive Tomita–Takesaki Operators (`J R = (1 - R) J`, `J² = 1`) -/

/-- An antilinear operator `S : D(S) → H` is involutive if `S (D(S)) ⊆ D(S)` and
`S (S x) = x` on `D(S)`. -/
def IsInvolutive (S : ClosedDenselyDefinedAntilinearOp H) : Prop :=
  (∀ x : S.dom, S.toFun x ∈ S.dom) ∧
    ∀ (x : S.dom) (hx : S.toFun x ∈ S.dom), S.toFun ⟨S.toFun x, hx⟩ = x

section InvolutiveLaws

private def swapGraph (p : WithLp 2 (H × ConjHilbert H)) : WithLp 2 (H × ConjHilbert H) :=
  WithLp.toLp 2 ((WithLp.ofLp p).2.toConj, ⟨(WithLp.ofLp p).1⟩)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem swapGraph_involutive (p : WithLp 2 (H × ConjHilbert H)) :
    swapGraph (swapGraph p) = p :=
  prodL2_ext rfl rfl

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem swapGraph_add (p q : WithLp 2 (H × ConjHilbert H)) :
    swapGraph (p + q) = swapGraph p + swapGraph q :=
  prodL2_ext rfl rfl

omit [CompleteSpace H] in
private theorem swapGraph_smul (c : ℂ) (p : WithLp 2 (H × ConjHilbert H)) :
    swapGraph (c • p) = (star c) • swapGraph p := by
  refine prodL2_ext ?_ ?_
  · simp [swapGraph]
  · apply ConjHilbert.ext
    simp [swapGraph]

omit [CompleteSpace H] in
private theorem inner_swapGraph (p q : WithLp 2 (H × ConjHilbert H)) :
    ⟪swapGraph p, swapGraph q⟫_ℂ = ⟪q, p⟫_ℂ := by
  simp [swapGraph, WithLp.prod_inner_apply, add_comm]

private theorem swapGraph_mem_graph_iff (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (p : WithLp 2 (H × ConjHilbert H)) :
    swapGraph p ∈ S.toLinearConj.graph ↔ p ∈ S.toLinearConj.graph := by
  have hDir : ∀ q : WithLp 2 (H × ConjHilbert H),
      q ∈ S.toLinearConj.graph → swapGraph q ∈ S.toLinearConj.graph := by
    rintro q ⟨hq1, hq2⟩
    have hVal : S.toFun ⟨(WithLp.ofLp q).1, hq1⟩ = (WithLp.ofLp q).2.toConj :=
      congrArg ConjHilbert.toConj hq2
    have hDom : (WithLp.ofLp (swapGraph q)).1 ∈ S.dom := by
      change (WithLp.ofLp q).2.toConj ∈ S.dom
      rw [← hVal]
      exact hInv.1 ⟨(WithLp.ofLp q).1, hq1⟩
    refine ⟨hDom, ?_⟩
    apply ConjHilbert.ext
    change S.toFun ⟨(WithLp.ofLp q).2.toConj, hDom⟩ = (WithLp.ofLp q).1
    have hSub : (⟨(WithLp.ofLp q).2.toConj, hDom⟩ : S.dom) =
        ⟨S.toFun ⟨(WithLp.ofLp q).1, hq1⟩, by
          rw [hVal]; exact hDom⟩ := by
      ext; exact hVal.symm
    rw [hSub, hInv.2 ⟨(WithLp.ofLp q).1, hq1⟩]
  exact ⟨fun h => swapGraph_involutive p ▸ hDir (swapGraph p) h, hDir p⟩

theorem graphProj_swapGraph (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive)
    (p : WithLp 2 (H × ConjHilbert H)) :
    S.toLinearConj.graphProj (swapGraph p) = swapGraph (S.toLinearConj.graphProj p) := by
  change S.toLinearConj.graph.starProjection (swapGraph p) = _
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · rw [swapGraph_mem_graph_iff S hInv]
    exact Submodule.starProjection_apply_mem S.toLinearConj.graph p
  · intro w hw
    have hSwapW : swapGraph w ∈ S.toLinearConj.graph :=
      (swapGraph_mem_graph_iff S hInv w).mpr hw
    have hSub : swapGraph p - swapGraph (S.toLinearConj.graphProj p) =
        swapGraph (p - S.toLinearConj.graphProj p) :=
      prodL2_ext rfl rfl
    nth_rw 1 [← swapGraph_involutive w]
    rw [hSub, inner_swapGraph]
    have hOrtho := Submodule.starProjection_inner_eq_zero p (swapGraph w) hSwapW
    rw [← inner_eq_zero_symm]
    exact hOrtho

theorem rangeProjQ_eq_modularResolvent (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    (S.toLinearConj.rangeProjQ ⟨x⟩).toConj = S.modularResolvent x := by
  have hSwapInr : swapGraph (lpInr H (ConjHilbert H) ⟨x⟩) = lpInl H (ConjHilbert H) x :=
    prodL2_ext rfl rfl
  have hP := congrArg (fun p => (WithLp.ofLp p).1)
    (graphProj_swapGraph S hInv (lpInr H (ConjHilbert H) ⟨x⟩))
  rw [hSwapInr] at hP
  exact hP.symm

theorem boundedOpB_anti_symm (S : ClosedDenselyDefinedAntilinearOp H) (hInv : S.IsInvolutive)
    (x y : H) :
    ⟪x, (S.toLinearConj.boundedOpB y).toConj⟫_ℂ =
      ⟪y, (S.toLinearConj.boundedOpB x).toConj⟫_ℂ := by
  have hSwapInr : swapGraph (lpInr H (ConjHilbert H) ⟨y⟩) = lpInl H (ConjHilbert H) y :=
    prodL2_ext rfl rfl
  have hOff : S.toLinearConj.offDiagU ⟨y⟩ = (S.toLinearConj.boundedOpB y).toConj := by
    have hP := congrArg (fun p => (WithLp.ofLp p).2.toConj)
      (graphProj_swapGraph S hInv (lpInr H (ConjHilbert H) ⟨y⟩))
    rw [hSwapInr] at hP
    exact hP.symm
  have hOff2 : S.toLinearConj.offDiagU ⟨y⟩ =
      (ContinuousLinearMap.adjoint S.toLinearConj.boundedOpB) ⟨y⟩ :=
    congrArg (fun F => F ⟨y⟩) S.toLinearConj.offDiagU_eq_adjoint_boundedOpB
  calc
    ⟪x, (S.toLinearConj.boundedOpB y).toConj⟫_ℂ
        = ⟪x, S.toLinearConj.offDiagU ⟨y⟩⟫_ℂ := by rw [hOff]
    _ = ⟪x, (ContinuousLinearMap.adjoint S.toLinearConj.boundedOpB) ⟨y⟩⟫_ℂ := by rw [hOff2]
    _ = ⟪S.toLinearConj.boundedOpB x, (⟨y⟩ : ConjHilbert H)⟫_ℂ :=
          ContinuousLinearMap.adjoint_inner_right S.toLinearConj.boundedOpB x ⟨y⟩
    _ = ⟪y, (S.toLinearConj.boundedOpB x).toConj⟫_ℂ := rfl

/-- **Bounded Möbius Modular Conjugation Law (form 1):** `R (J x) = J ((1 - R) x)`. -/
theorem modularResolvent_comp_modularConjugation (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    S.modularResolvent (S.modularConjugation x) =
      S.modularConjugation ((1 - S.modularResolvent) x) := by
  have hQ := S.rangeProjQ_eq_modularResolvent hInv (S.modularConjugation x)
  have hQP := congrArg (fun F => (F x).toConj) S.toLinearConj.rangeProjQ_comp_polar
  change (S.toLinearConj.rangeProjQ ⟨S.modularConjugation x⟩).toConj =
    S.modularConjugation ((1 - S.modularResolvent) x) at hQP
  rw [← hQ, hQP]

/-- **Bounded Möbius Modular Conjugation Law (form 2):** `J (R x) = (1 - R) (J x)`. -/
theorem modularConjugation_modularResolvent (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    S.modularConjugation (S.modularResolvent x) =
      (1 - S.modularResolvent) (S.modularConjugation x) := by
  have h := S.modularResolvent_comp_modularConjugation hInv x
  change S.modularResolvent (S.modularConjugation x) =
    S.modularConjugation (x - S.modularResolvent x) at h
  rw [map_sub] at h
  have h1 := congrArg (S.modularConjugation x - ·) h
  have hL : S.modularConjugation x - S.modularResolvent (S.modularConjugation x) =
      (1 - S.modularResolvent) (S.modularConjugation x) := rfl
  have hR :
      S.modularConjugation x -
          (S.modularConjugation x - S.modularConjugation (S.modularResolvent x)) =
        S.modularConjugation (S.modularResolvent x) :=
    sub_sub_cancel _ _
  rw [hL, hR] at h1
  exact h1.symm

theorem one_sub_modularResolvent_injective (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) :
    Function.Injective ((1 : H →L[ℂ] H) - S.modularResolvent) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hRx : S.modularResolvent x = x := (sub_eq_zero.mp hx).symm
  have hNormSq : (‖S.toLinearConj.boundedOpB x‖ : ℂ) ^ 2 = 0 := by
    have hL :
        (‖S.toLinearConj.boundedOpB x‖ : ℂ) ^ 2 =
          ⟪x, ((ContinuousLinearMap.adjoint S.toLinearConj.boundedOpB).comp
            S.toLinearConj.boundedOpB) x⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      simp
    have hx' : (1 - S.toLinearConj.resolventR) x = 0 := hx
    rw [hL, S.toLinearConj.adjoint_boundedOpB_comp_boundedOpB,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx', map_zero, inner_zero_right]
  have hRealSq : ‖S.toLinearConj.boundedOpB x‖ ^ 2 = 0 := by exact_mod_cast hNormSq
  have hBx : S.toLinearConj.boundedOpB x = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hRealSq)
  have hxDom : x ∈ S.dom := by
    rw [← hRx]
    exact S.modularResolvent_mem_dom x
  have hSx0 : S.toFun ⟨x, hxDom⟩ = 0 := by
    have hSub : (⟨x, hxDom⟩ : S.dom) = ⟨S.modularResolvent x, S.modularResolvent_mem_dom x⟩ := by
      ext; exact hRx.symm
    rw [hSub]
    have hB := congrArg ConjHilbert.toConj (S.toLinearConj.toFun_resolventR x)
    change S.toFun ⟨S.modularResolvent x, S.modularResolvent_mem_dom x⟩ =
      (S.toLinearConj.boundedOpB x).toConj at hB
    rw [hB, hBx]
    rfl
  have hDom0 : S.toFun ⟨x, hxDom⟩ ∈ S.dom := hInv.1 ⟨x, hxDom⟩
  have hSSx := hInv.2 ⟨x, hxDom⟩ hDom0
  have h0Sub : (⟨S.toFun ⟨x, hxDom⟩, hDom0⟩ : S.dom) = 0 := by
    ext; exact hSx0
  rw [h0Sub, map_zero] at hSSx
  exact hSSx.symm

/-- For involutive `S`, `closure (range (Δ^{1/2} (1 + Δ)⁻¹)) = ⊤`. -/
theorem modRangeClosure_eq_top_of_isInvolutive (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) :
    S.toLinearConj.modRangeClosure = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro y hy
  have hModY : S.toLinearConj.modFactor y = 0 := by
    have hMem : S.toLinearConj.modFactor (S.toLinearConj.modFactor y) ∈
        S.toLinearConj.modRangeClosure :=
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _)
    have hInn0 : ⟪S.toLinearConj.modFactor (S.toLinearConj.modFactor y), y⟫_ℂ = 0 := hy _ hMem
    have hAdj : ContinuousLinearMap.adjoint S.toLinearConj.modFactor = S.toLinearConj.modFactor := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact S.toLinearConj.modFactor_isSelfAdjoint.star_eq
    have hNorm0 : ⟪S.toLinearConj.modFactor y, S.toLinearConj.modFactor y⟫_ℂ = 0 := by
      calc
        ⟪S.toLinearConj.modFactor y, S.toLinearConj.modFactor y⟫_ℂ
            = ⟪S.toLinearConj.modFactor y,
                ContinuousLinearMap.adjoint S.toLinearConj.modFactor y⟫_ℂ := by rw [hAdj]
        _ = ⟪S.toLinearConj.modFactor (S.toLinearConj.modFactor y), y⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right _ _ _
        _ = 0 := hInn0
    exact inner_self_eq_zero.mp hNorm0
  have hSubY : S.toLinearConj.sqrtOneSubR y = 0 :=
    (S.toLinearConj.modFactor_eq_zero_iff_sqrtOneSubR_eq_zero y).mp hModY
  have hOneSub : (1 - S.modularResolvent) y = 0 := by
    change (1 - S.toLinearConj.resolventR) y = 0
    rw [← S.toLinearConj.sqrtOneSubR_mul_self]
    change S.toLinearConj.sqrtOneSubR (S.toLinearConj.sqrtOneSubR y) = 0
    rw [hSubY, map_zero]
  exact (Submodule.mem_bot ℂ).mpr
    ((injective_iff_map_eq_zero _).mp (S.one_sub_modularResolvent_injective hInv) y hOneSub)

/-- **Full Anti-Unitarity of Modular Conjugation:** `⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ` for all `u, v : H`. -/
theorem modularConjugation_antiunitary_all (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (u v : H) :
    ⟪S.modularConjugation u, S.modularConjugation v⟫_ℂ = ⟪v, u⟫_ℂ := by
  have hTop := S.modRangeClosure_eq_top_of_isInvolutive hInv
  have hu : u ∈ (LinearMap.range S.modularHalfBounded.toLinearMap).topologicalClosure := by
    change u ∈ S.toLinearConj.modRangeClosure
    rw [hTop]
    exact Submodule.mem_top
  have hv : v ∈ (LinearMap.range S.modularHalfBounded.toLinearMap).topologicalClosure := by
    change v ∈ S.toLinearConj.modRangeClosure
    rw [hTop]
    exact Submodule.mem_top
  exact S.modularConjugation_antiisometry hu hv

private noncomputable def modularConjugationAdj (S : ClosedDenselyDefinedAntilinearOp H)
    (x : H) : H :=
  (ContinuousLinearMap.adjoint S.toLinearConj.polarPartialIsometry) ⟨x⟩

private theorem modularConjugationAdj_modularConjugation (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    S.modularConjugationAdj (S.modularConjugation x) = x := by
  unfold modularConjugationAdj
  have hAdj := congrArg (fun F => F x) S.toLinearConj.adjoint_polar_comp_polar
  change (ContinuousLinearMap.adjoint S.toLinearConj.polarPartialIsometry)
      ⟨S.modularConjugation x⟩ =
    S.toLinearConj.modRangeClosure.starProjection x at hAdj
  have hProjX : S.toLinearConj.modRangeClosure.starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr
      (by rw [S.modRangeClosure_eq_top_of_isInvolutive hInv]; exact Submodule.mem_top)
  rw [hAdj, hProjX]

private theorem modularConjugation_modularConjugationAdj (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    S.modularConjugation (S.modularConjugationAdj x) = x := by
  have h1 := congrArg (fun F => F ⟨x⟩)
    S.toLinearConj.polar_comp_one_sub_resolventR_comp_adjoint_polar
  have hQ : (S.toLinearConj.rangeProjQ ⟨x⟩).toConj = S.modularResolvent x :=
    S.rangeProjQ_eq_modularResolvent hInv x
  have hL := congrArg ConjHilbert.toConj h1
  rw [hQ] at hL
  have hL2 :
      S.modularConjugation ((1 - S.modularResolvent) (S.modularConjugationAdj x)) =
        S.modularResolvent x := hL
  have hComm :
      S.modularConjugation ((1 - S.modularResolvent) (S.modularConjugationAdj x)) =
        S.modularResolvent (S.modularConjugation (S.modularConjugationAdj x)) := by
    have hMC := S.modularResolvent_comp_modularConjugation hInv (S.modularConjugationAdj x)
    have hJAdj := S.modularConjugationAdj_modularConjugation hInv
      (S.modularConjugation (S.modularConjugationAdj x))
    -- Use `modularResolvent (J u) = J ((1 - R) u)` directly
    exact (S.modularResolvent_comp_modularConjugation hInv (S.modularConjugationAdj x)).symm
  rw [hComm] at hL2
  exact S.modularResolvent_injective hL2

/-- **Commutation of Modular Half-Operator with Modular Conjugation:**
`Δ^{1/2}(1 + Δ)⁻¹ (J x) = J (Δ^{1/2}(1 + Δ)⁻¹ x)`. -/
theorem modularHalfBounded_modularConjugation (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    S.modularHalfBounded (S.modularConjugation x) =
      S.modularConjugation (S.modularHalfBounded x) := by
  let A : H →L[ℂ] H :=
    { toLinearMap :=
        { toFun := fun y => S.modularConjugationAdj (S.modularHalfBounded (S.modularConjugation y))
          map_add' := fun u v => by
            unfold modularConjugationAdj
            have hAdd :
                (⟨S.modularHalfBounded (S.modularConjugation (u + v))⟩ : ConjHilbert H) =
                  ⟨S.modularHalfBounded (S.modularConjugation u)⟩ +
                    ⟨S.modularHalfBounded (S.modularConjugation v)⟩ := by
              apply ConjHilbert.ext
              simp [map_add]
            rw [hAdd, map_add]
          map_smul' := fun c u => by
            unfold modularConjugationAdj
            simp only [RingHom.id_apply]
            have hSmul :
                (⟨S.modularHalfBounded (S.modularConjugation (c • u))⟩ : ConjHilbert H) =
                  c • (⟨S.modularHalfBounded (S.modularConjugation u)⟩ : ConjHilbert H) := by
              apply ConjHilbert.ext
              rw [map_smulₛₗ S.modularConjugation c u, map_smul S.modularHalfBounded]
              rfl
            rw [hSmul, map_smul] }
      cont :=
        (ContinuousLinearMap.adjoint S.toLinearConj.polarPartialIsometry).continuous.comp
          (ConjHilbert.continuous_ofConj.comp
            (S.modularHalfBounded.continuous.comp S.modularConjugation.continuous)) }
  have hAdjA : ∀ u v : H, ⟪u, A v⟫_ℂ = ⟪S.modularHalfBounded (S.modularConjugation v),
      S.modularConjugation u⟫_ℂ := by
    intro u v
    change ⟪u, (ContinuousLinearMap.adjoint S.toLinearConj.polarPartialIsometry)
      ⟨S.modularHalfBounded (S.modularConjugation v)⟩⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hAPos : A.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro u
    have hAu : ⟪A u, u⟫_ℂ = ⟪S.modularConjugation u, S.modularHalfBounded (S.modularConjugation u)⟫_ℂ := by
      calc
        ⟪A u, u⟫_ℂ = star ⟪u, A u⟫_ℂ := (inner_conj_symm (A u) u).symm
        _ = star ⟪S.modularHalfBounded (S.modularConjugation u), S.modularConjugation u⟫_ℂ := by
              rw [hAdjA u u]
        _ = ⟪S.modularConjugation u, S.modularHalfBounded (S.modularConjugation u)⟫_ℂ :=
              inner_conj_symm _ _
    have hModPos := (ContinuousLinearMap.isPositive_iff_complex S.modularHalfBounded).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp S.toLinearConj.modFactor_nonneg)
      (S.modularConjugation u)
    have hEqSym :
        ⟪S.modularConjugation u, S.modularHalfBounded (S.modularConjugation u)⟫_ℂ =
          ⟪S.modularHalfBounded (S.modularConjugation u), S.modularConjugation u⟫_ℂ := by
      rw [← inner_conj_symm (S.modularConjugation u) _, ← hModPos.1]
      simp [Complex.conj_ofReal]
    rw [hAu, hEqSym]
    exact hModPos
  have hASq : A * A = S.modularResolvent * (1 - S.modularResolvent) := by
    ext u
    have hJ : S.modularConjugation (S.modularConjugationAdj
        (S.modularHalfBounded (S.modularConjugation u))) =
        S.modularHalfBounded (S.modularConjugation u) :=
      S.modularConjugation_modularConjugationAdj hInv _
    have hMSq : S.modularHalfBounded (S.modularHalfBounded (S.modularConjugation u)) =
        (S.modularResolvent * (1 - S.modularResolvent)) (S.modularConjugation u) :=
      congrArg (fun F => F (S.modularConjugation u)) S.toLinearConj.modFactor_mul_self
    have hCommR :
        (S.modularResolvent * (1 - S.modularResolvent)) (S.modularConjugation u) =
          S.modularConjugation ((S.modularResolvent * (1 - S.modularResolvent)) u) := by
      change S.modularResolvent ((1 - S.modularResolvent) (S.modularConjugation u)) =
        S.modularConjugation (S.modularResolvent ((1 - S.modularResolvent) u))
      calc
        S.modularResolvent ((1 - S.modularResolvent) (S.modularConjugation u))
            = S.modularResolvent (S.modularConjugation (S.modularResolvent u)) := by
              rw [S.modularConjugation_modularResolvent hInv u]
        _ = S.modularConjugation ((1 - S.modularResolvent) (S.modularResolvent u)) :=
              S.modularResolvent_comp_modularConjugation hInv (S.modularResolvent u)
        _ = S.modularConjugation (S.modularResolvent ((1 - S.modularResolvent) u)) := by
              congr 1
              simp [sub_apply, map_sub]
    change S.modularConjugationAdj (S.modularHalfBounded (S.modularConjugation
      (S.modularConjugationAdj (S.modularHalfBounded (S.modularConjugation u))))) =
      (S.modularResolvent * (1 - S.modularResolvent)) u
    rw [hJ, hMSq, hCommR]
    exact S.modularConjugationAdj_modularConjugation hInv _
  have hProdNonneg : 0 ≤ S.modularResolvent * (1 - S.modularResolvent) := by
    change 0 ≤ S.toLinearConj.resolventR * (1 - S.toLinearConj.resolventR)
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr (by
      rw [← S.toLinearConj.adjoint_boundedOpB_comp_boundedOpB]
      have hConj := ContinuousLinearMap.IsPositive.adjoint_conj ContinuousLinearMap.isPositive_one
        S.toLinearConj.boundedOpB
      have hOne : (1 : ConjHilbert H →L[ℂ] ConjHilbert H) = ContinuousLinearMap.id ℂ _ := rfl
      rw [hOne, ContinuousLinearMap.id_comp] at hConj
      exact hConj)
  have hModEq : A = S.modularHalfBounded := by
    have h1 : CFC.sqrt (S.modularResolvent * (1 - S.modularResolvent)) = A :=
      (CFC.sqrt_eq_iff (S.modularResolvent * (1 - S.modularResolvent)) A
        hProdNonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hAPos)).mpr hASq
    have h2 : CFC.sqrt (S.modularResolvent * (1 - S.modularResolvent)) = S.modularHalfBounded :=
      (CFC.sqrt_eq_iff (S.modularResolvent * (1 - S.modularResolvent)) S.modularHalfBounded
        hProdNonneg S.toLinearConj.modFactor_nonneg).mpr S.toLinearConj.modFactor_mul_self
    exact h1.symm.trans h2
  have hAx := congrArg (fun F => F x) hModEq
  change S.modularConjugationAdj (S.modularHalfBounded (S.modularConjugation x)) =
    S.modularHalfBounded x at hAx
  calc
    S.modularHalfBounded (S.modularConjugation x)
        = S.modularConjugation (S.modularConjugationAdj
            (S.modularHalfBounded (S.modularConjugation x))) :=
          (S.modularConjugation_modularConjugationAdj hInv _).symm
    _ = S.modularConjugation (S.modularHalfBounded x) := by rw [hAx]

/-- **Tomita–Takesaki Modular Conjugation Involution:** `J (J x) = x` for all `x : H`. -/
theorem modularConjugation_involutive (S : ClosedDenselyDefinedAntilinearOp H)
    (hInv : S.IsInvolutive) (x : H) :
    S.modularConjugation (S.modularConjugation x) = x := by
  have hSymmRange : ∀ a b : H,
      ⟪S.modularConjugation (S.modularHalfBounded a), S.modularHalfBounded b⟫_ℂ =
        ⟪S.modularConjugation (S.modularHalfBounded b), S.modularHalfBounded a⟫_ℂ := by
    intro a b
    have hJMa : S.modularConjugation (S.modularHalfBounded a) =
        (S.toLinearConj.boundedOpB a).toConj := by
      have h := congrArg ConjHilbert.toConj
        (congrArg (fun F => F a) S.toLinearConj.polar_factorization)
      exact h
    have hJMb : S.modularConjugation (S.modularHalfBounded b) =
        (S.toLinearConj.boundedOpB b).toConj := by
      have h := congrArg ConjHilbert.toConj
        (congrArg (fun F => F b) S.toLinearConj.polar_factorization)
      exact h
    have hAdjMod : ContinuousLinearMap.adjoint S.modularHalfBounded = S.modularHalfBounded := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact S.toLinearConj.modFactor_isSelfAdjoint.star_eq
    calc
      ⟪S.modularConjugation (S.modularHalfBounded a), S.modularHalfBounded b⟫_ℂ
          = ⟪(S.toLinearConj.boundedOpB a).toConj, S.modularHalfBounded b⟫_ℂ := by rw [hJMa]
      _ = star ⟪S.modularHalfBounded b, (S.toLinearConj.boundedOpB a).toConj⟫_ℂ :=
            (inner_conj_symm _ _).symm
      _ = star ⟪a, (S.toLinearConj.boundedOpB (S.modularHalfBounded b)).toConj⟫_ℂ := by
            rw [S.boundedOpB_anti_symm hInv (S.modularHalfBounded b) a]
      _ = ⟪(S.toLinearConj.boundedOpB (S.modularHalfBounded b)).toConj, a⟫_ℂ :=
            inner_conj_symm _ _
      _ = ⟪S.modularConjugation (S.modularHalfBounded (S.modularHalfBounded b)), a⟫_ℂ := by
            have h := congrArg ConjHilbert.toConj
              (congrArg (fun F => F (S.modularHalfBounded b)) S.toLinearConj.polar_factorization)
            have h' : S.modularConjugation (S.modularHalfBounded (S.modularHalfBounded b)) =
                (S.toLinearConj.boundedOpB (S.modularHalfBounded b)).toConj := h
            rw [h']
      _ = ⟪S.modularHalfBounded (S.modularConjugation (S.modularHalfBounded b)), a⟫_ℂ := by
            rw [S.modularHalfBounded_modularConjugation hInv (S.modularHalfBounded b)]
      _ = ⟪ContinuousLinearMap.adjoint S.modularHalfBounded
            (S.modularConjugation (S.modularHalfBounded b)), a⟫_ℂ := by rw [hAdjMod]
      _ = ⟪S.modularConjugation (S.modularHalfBounded b), S.modularHalfBounded a⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
  have hDenseM : DenseRange S.modularHalfBounded := by
    rw [denseRange_iff_closure_range]
    have hTop := S.modRangeClosure_eq_top_of_isInvolutive hInv
    change closure (LinearMap.range S.modularHalfBounded.toLinearMap : Set H) = Set.univ
    have hSub : (LinearMap.range S.modularHalfBounded.toLinearMap).topologicalClosure = ⊤ := hTop
    exact congrArg (fun U : Submodule ℂ H => (U : Set H)) hSub
  have hSymmAll : ∀ u v : H,
      ⟪S.modularConjugation u, v⟫_ℂ = ⟪S.modularConjugation v, u⟫_ℂ := by
    intro u v
    have h1 : ∀ a : H,
        ⟪S.modularConjugation (S.modularHalfBounded a), v⟫_ℂ =
          ⟪S.modularConjugation v, S.modularHalfBounded a⟫_ℂ := by
      intro a
      refine hDenseM.induction ?_ (isClosed_eq
        (continuous_const.inner continuous_id)
        ((S.modularConjugation.continuous.inner continuous_const))) v
      rintro _ ⟨b, rfl⟩
      exact hSymmRange a b
    refine hDenseM.induction ?_ (isClosed_eq
      (S.modularConjugation.continuous.inner continuous_const)
      (continuous_const.inner continuous_id)) u
    rintro _ ⟨a, rfl⟩
    exact h1 a
  refine ext_inner_right ℂ fun y => ?_
  rw [hSymmAll (S.modularConjugation x) y, S.modularConjugation_antiunitary_all hInv y x]

end InvolutiveLaws

end ClosedDenselyDefinedAntilinearOp

end ConjugateHilbertAndTomita

/-! ### 4. Krein Graph Symmetry `J_graph = [[0, -i], [i, 0]]` on `H ⊕ H` -/

section KreinGraphSymmetry

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Krein fundamental symmetry `J_graph(x, y) = (-i • y, i • x)` on `WithLp 2 (H × H)`. -/
noncomputable def kreinGraphSymm (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
  (-Complex.I) • (TomitaGraphPolar.lpInl H H).comp (TomitaGraphPolar.lpSnd H H) +
    Complex.I • (TomitaGraphPolar.lpInr H H).comp (TomitaGraphPolar.lpFst H H)

@[simp]
theorem kreinGraphSymm_apply (p : WithLp 2 (H × H)) :
    kreinGraphSymm H p =
      WithLp.toLp 2 ((-Complex.I) • (WithLp.ofLp p).2, Complex.I • (WithLp.ofLp p).1) :=
  prodL2_ext (by simp [kreinGraphSymm]) (by simp [kreinGraphSymm])

theorem kreinGraphSymm_sq :
    kreinGraphSymm H * kreinGraphSymm H = 1 := by
  refine ContinuousLinearMap.ext fun p => prodL2_ext ?_ ?_
  · simp [ContinuousLinearMap.mul_def, smul_smul, Complex.I_mul_I]
  · simp [ContinuousLinearMap.mul_def, smul_smul, Complex.I_mul_I]

theorem kreinGraphSymm_isSelfAdjoint [CompleteSpace H] :
    IsSelfAdjoint (kreinGraphSymm H) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun p => ext_inner_left ℂ fun q => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [WithLp.prod_inner_apply, inner_smul_left, inner_smul_right]
  ring

theorem inner_kreinGraphSymm (p q : WithLp 2 (H × H)) :
    ⟪p, kreinGraphSymm H q⟫_ℂ =
      Complex.I * (⟪(WithLp.ofLp p).1, (WithLp.ofLp q).2⟫_ℂ * (-1) +
        ⟪(WithLp.ofLp p).2, (WithLp.ofLp q).1⟫_ℂ) := by
  simp [WithLp.prod_inner_apply, inner_smul_right]
  ring

/-- **Krein Isotropy Characterization of Symmetric Operators:**
`T : D(T) → H` is symmetric on `D(T)` if and only if its graph `Γ(T) ⊆ WithLp 2 (H × H)`
is `J_graph`-isotropic (`∀ p q ∈ Γ(T), ⟪p, J_graph q⟫ = 0`). -/
theorem isSymmetric_iff_graph_kreinIsotropic [CompleteSpace H]
    (T : ClosedDenselyDefinedOp H H) :
    (∀ x y : T.dom, ⟪T.toFun x, (y : H)⟫_ℂ = ⟪(x : H), T.toFun y⟫_ℂ) ↔
      (∀ p ∈ T.graph, ∀ q ∈ T.graph, ⟪p, kreinGraphSymm H q⟫_ℂ = 0) := by
  constructor
  · intro hSymm p hp q hq
    rcases hp with ⟨hx, hpEq⟩
    rcases hq with ⟨hy, hqEq⟩
    rw [inner_kreinGraphSymm, ← hpEq, ← hqEq, hSymm ⟨_, hx⟩ ⟨_, hy⟩]
    ring
  · intro hIso x y
    let p : WithLp 2 (H × H) := WithLp.toLp 2 ((x : H), T.toFun x)
    let q : WithLp 2 (H × H) := WithLp.toLp 2 ((y : H), T.toFun y)
    have hp : p ∈ T.graph := ⟨x.2, rfl⟩
    have hq : q ∈ T.graph := ⟨y.2, rfl⟩
    have h0 := hIso p hp q hq
    rw [inner_kreinGraphSymm] at h0
    have hSub : ⟪(x : H), T.toFun y⟫_ℂ * (-1) + ⟪T.toFun x, (y : H)⟫_ℂ = 0 :=
      (mul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    linear_combination hSub

end KreinGraphSymmetry

end InfoGeometry.Analysis.TomitaGraphPolar
