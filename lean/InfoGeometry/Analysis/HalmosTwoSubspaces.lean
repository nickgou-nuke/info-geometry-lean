/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.RieffelVanDaeleModularBridge
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Halmos's Two-Subspaces Theorem (`H = M₁₁ ⊕ M₁₀ ⊕ M₀₁ ⊕ M₀₀ ⊕ M_gen`)

Formalizes the universal structural engine behind two-projection operator algebra in any complex
Hilbert space `H`:

1. **Five-Way Orthogonal Decomposition (`section FiveWayDecomposition`):**
   For closed subspaces `M, N ≤ H`, defines the four corner eigenspaces
   `M₁₁ := M ⊓ N`, `M₁₀ := M ⊓ Nᗮ`, `M₀₁ := Mᗮ ⊓ N`, `M₀₀ := Mᗮ ⊓ Nᗮ`, and their common
   orthogonal complement `M_gen := (M₁₁ ⊔ M₁₀ ⊔ M₀₁ ⊔ M₀₀)ᗮ`.
   Proves:
   - Pairwise orthogonality of all five subspaces,
   - Exact projection formulas of `M.starProjection` and `N.starProjection` on each corner,
   - Invariance of `M_gen` under both `M.starProjection` and `N.starProjection`,
   - Five-term orthogonal vector and Pythagorean norm decompositions (`halmos_five_way_decomp`,
     `halmos_five_way_norm_sq`),
   - Restriction `mGenLeft`, `mGenRight ≤ mGen M N` sits in genuine `IsGenericPosition`
     (`isGenericPosition_mGen`).

2. **Halmos Block-Matrix Unitary Equivalence in Generic Position (`section HalmosGenericUnitary`):**
   When `IsGenericPosition M N` holds (`M₁₁ = M₁₀ = M₀₁ = M₀₀ = ⊥`), constructs:
   - The compression `halmosComp M N := P_M P_N|_M : M →L[ℂ] M` (`0 ≤ halmosComp ≤ 1`),
   - Positive commuting square roots `C := opSqrt (halmosComp M N)` and
     `S := opSqrt (1 - halmosComp M N)` satisfying `C² + S² = 1`, `C S = S C`, and dense
     injective range,
   - The canonical unitary `halmosOrthoEquiv : M ≃ₗᵢ[ℂ] Mᗮ` extending `(C S) x ↦ P_{Mᗮ} (P_N x)`,
   - The total unitary equivalence `halmosEquiv : H ≃ₗᵢ[ℂ] WithLp 2 (M × M)` conjugating:
     * `M.starProjection` to `diag (1, 0)`,
     * `N.starProjection` to `[[C², CS], [CS, S²]]`,
     * and the abstract two-projection generators `P_M + P_N - 1` and `P_M - P_N` to
       `[[C², CS], [CS, -C²]]` and `[[S², -CS], [-CS, -S²]]` (matching `two_idem_anticomm` and
       `two_idem_sq_sum`).
-/

namespace InfoGeometry.Analysis.HalmosTwoSubspaces

open scoped Topology InnerProductSpace ComplexOrder CStarAlgebra
open InfoGeometry.Analysis.RieffelVanDaeleModular

universe u

/-! ### 0. Generic Contraction Square-Root Helper -/

section GenericContractionSqrt

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Operator square root `CFC.sqrt A` on a Hilbert space `E`. -/
noncomputable def opSqrt (A : E →L[ℂ] E) : E →L[ℂ] E :=
  CFC.sqrt A

theorem opSqrt_nonneg (A : E →L[ℂ] E) : 0 ≤ opSqrt A :=
  CFC.sqrt_nonneg A

theorem opSqrt_isSelfAdjoint (A : E →L[ℂ] E) : IsSelfAdjoint (opSqrt A) :=
  .of_nonneg (opSqrt_nonneg A)

theorem opSqrt_mul_self {A : E →L[ℂ] E} (hA : 0 ≤ A) : opSqrt A * opSqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA

theorem opSqrt_comm_one_sub {A : E →L[ℂ] E} (hA0 : 0 ≤ A) (hA1 : 0 ≤ 1 - A) :
    opSqrt A * opSqrt (1 - A) = opSqrt (1 - A) * opSqrt A := by
  have hSA : IsSelfAdjoint A := .of_nonneg hA0
  have hSpec : spectrum ℝ A ⊆ Set.Icc 0 1 := by
    intro r hr
    refine ⟨spectrum_nonneg_of_nonneg hA0 hr, ?_⟩
    have h1 : 1 - A = cfc (fun t : ℝ => 1 - t) A := by
      rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => t) A
          continuousOn_const continuous_id.continuousOn,
        cfc_const_one ℝ A, cfc_id' ℝ A]
    have hMap : 1 - r ∈ spectrum ℝ (1 - A) := by
      rw [h1, cfc_map_spectrum (fun t : ℝ => 1 - t) A hSA
        (continuous_const.sub continuous_id).continuousOn]
      exact ⟨r, hr, rfl⟩
    linarith [spectrum_nonneg_of_nonneg hA1 hMap]
  have hC : opSqrt A = cfc Real.sqrt A := by
    unfold opSqrt
    have hNonneg : 0 ≤ cfc Real.sqrt A := cfc_nonneg fun r _ => Real.sqrt_nonneg r
    have hSq : cfc Real.sqrt A * cfc Real.sqrt A = A := by
      have hCont : ContinuousOn Real.sqrt (spectrum ℝ A) := continuous_id.sqrt.continuousOn
      rw [← cfc_mul Real.sqrt Real.sqrt A hCont hCont]
      have hId : cfc (fun r : ℝ => Real.sqrt r * Real.sqrt r) A = cfc (fun r : ℝ => r) A :=
        cfc_congr fun r hr => Real.mul_self_sqrt (hSpec hr).1
      rw [hId, cfc_id' ℝ A]
    exact (CFC.sqrt_eq_iff A (cfc Real.sqrt A) hA0 hNonneg).mpr hSq
  have hS : opSqrt (1 - A) = cfc (fun r : ℝ => Real.sqrt (1 - r)) A := by
    unfold opSqrt
    have hNonneg : 0 ≤ cfc (fun r : ℝ => Real.sqrt (1 - r)) A :=
      cfc_nonneg fun r _ => Real.sqrt_nonneg (1 - r)
    have hSq : cfc (fun r : ℝ => Real.sqrt (1 - r)) A * cfc (fun r : ℝ => Real.sqrt (1 - r)) A = 1 - A := by
      have hCont : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ A) :=
        (continuous_const.sub continuous_id).sqrt.continuousOn
      rw [← cfc_mul _ _ A hCont hCont]
      have hId : cfc (fun r : ℝ => Real.sqrt (1 - r) * Real.sqrt (1 - r)) A = cfc (fun r : ℝ => 1 - r) A :=
        cfc_congr fun r hr => Real.mul_self_sqrt (sub_nonneg.mpr (hSpec hr).2)
      rw [hId, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun r : ℝ => r) A
          continuousOn_const continuous_id.continuousOn,
        cfc_const_one ℝ A, cfc_id' ℝ A]
    exact (CFC.sqrt_eq_iff (1 - A) (cfc (fun r : ℝ => Real.sqrt (1 - r)) A) hA1 hNonneg).mpr hSq
  rw [hC, hS]
  have hC1 : ContinuousOn Real.sqrt (spectrum ℝ A) := continuous_id.sqrt.continuousOn
  have hC2 : ContinuousOn (fun r : ℝ => Real.sqrt (1 - r)) (spectrum ℝ A) :=
    (continuous_const.sub continuous_id).sqrt.continuousOn
  rw [← cfc_mul _ _ A hC1 hC2, ← cfc_mul _ _ A hC2 hC1]
  exact cfc_congr fun r _ => mul_comm _ _

private theorem denseRange_of_selfAdjoint_injective {T : E →L[ℂ] E}
    (hSA : IsSelfAdjoint T) (hInj : Function.Injective T) :
    DenseRange T := by
  have hBot : (LinearMap.range T.toLinearMap : Submodule ℂ E)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have hAdj : ContinuousLinearMap.adjoint T = T := by
      rw [← ContinuousLinearMap.star_eq_adjoint]
      exact hSA.star_eq
    have hTy : T y = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
      have h0 : ⟪T (T y), y⟫_ℂ = 0 := hy (T (T y)) ⟨T y, rfl⟩
      calc
        ⟪T y, T y⟫_ℂ = ⟪T y, ContinuousLinearMap.adjoint T y⟫_ℂ := by rw [hAdj]
        _ = ⟪T (T y), y⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T (T y) y
        _ = 0 := h0
    exact (injective_iff_map_eq_zero _).mp hInj y hTy
  have hTop : (LinearMap.range T.toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hBot, Submodule.bot_orthogonal_eq_top]
  intro x
  have hx : x ∈ ((LinearMap.range T.toLinearMap).topologicalClosure : Set E) := by
    rw [hTop]
    trivial
  exact hx

end GenericContractionSqrt

/-! ### 1. Five-Way Orthogonal Decomposition -/

section FiveWayDecomposition

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Intersection subspace `M₁₁ := M ⊓ N`. -/
noncomputable def m11 (M N : Submodule ℂ H) : Submodule ℂ H := M ⊓ N

/-- Intersection subspace `M₁₀ := M ⊓ Nᗮ`. -/
noncomputable def m10 (M N : Submodule ℂ H) : Submodule ℂ H := M ⊓ Nᗮ

/-- Intersection subspace `M₀₁ := Mᗮ ⊓ N`. -/
noncomputable def m01 (M N : Submodule ℂ H) : Submodule ℂ H := Mᗮ ⊓ N

/-- Intersection subspace `M₀₀ := Mᗮ ⊓ Nᗮ`. -/
noncomputable def m00 (M N : Submodule ℂ H) : Submodule ℂ H := Mᗮ ⊓ Nᗮ

/-- Generic-position subspace `M_gen := (M₁₁ ⊔ M₁₀ ⊔ M₀₁ ⊔ M₀₀)ᗮ`. -/
noncomputable def mGen (M N : Submodule ℂ H) : Submodule ℂ H :=
  (m11 M N ⊔ m10 M N ⊔ m01 M N ⊔ m00 M N)ᗮ

/-- Two closed subspaces sit in generic position when all four corners are trivial. -/
def IsGenericPosition (M N : Submodule ℂ H) : Prop :=
  M ⊓ N = ⊥ ∧ M ⊓ Nᗮ = ⊥ ∧ Mᗮ ⊓ N = ⊥ ∧ Mᗮ ⊓ Nᗮ = ⊥

section PairwiseOrthogonality

variable (M N : Submodule ℂ H)

theorem inner_eq_zero_m11_m10 {x y : H} (hx : x ∈ m11 M N) (hy : y ∈ m10 M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy.2 x hx.2

theorem inner_eq_zero_m11_m01 {x y : H} (hx : x ∈ m11 M N) (hy : y ∈ m01 M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy.1 x hx.1

theorem inner_eq_zero_m11_m00 {x y : H} (hx : x ∈ m11 M N) (hy : y ∈ m00 M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy.1 x hx.1

theorem inner_eq_zero_m10_m01 {x y : H} (hx : x ∈ m10 M N) (hy : y ∈ m01 M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy.1 x hx.1

theorem inner_eq_zero_m10_m00 {x y : H} (hx : x ∈ m10 M N) (hy : y ∈ m00 M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy.1 x hx.1

theorem inner_eq_zero_m01_m00 {x y : H} (hx : x ∈ m01 M N) (hy : y ∈ m00 M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy.2 x hx.2

theorem inner_eq_zero_m11_mGen {x y : H} (hx : x ∈ m11 M N) (hy : y ∈ mGen M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy x (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx)))

theorem inner_eq_zero_m10_mGen {x y : H} (hx : x ∈ m10 M N) (hy : y ∈ mGen M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy x (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hx)))

theorem inner_eq_zero_m01_mGen {x y : H} (hx : x ∈ m01 M N) (hy : y ∈ mGen M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy x (Submodule.mem_sup_left (Submodule.mem_sup_right hx))

theorem inner_eq_zero_m00_mGen {x y : H} (hx : x ∈ m00 M N) (hy : y ∈ mGen M N) :
    ⟪x, y⟫_ℂ = 0 :=
  hy x (Submodule.mem_sup_right hx)

end PairwiseOrthogonality

section CornerProjections

variable [CompleteSpace H] (M N : Submodule ℂ H) [CompleteSpace M] [CompleteSpace N]

omit [CompleteSpace H] in
private theorem isClosed_of_complete {K : Submodule ℂ H} [CompleteSpace K] :
    IsClosed (K : Set H) :=
  IsComplete.isClosed (completeSpace_coe_iff_isComplete.mp inferInstance)

instance instCompleteM11 : CompleteSpace (m11 M N) :=
  (isClosed_of_complete.inter isClosed_of_complete).completeSpace_coe

instance instCompleteM10 : CompleteSpace (m10 M N) :=
  (isClosed_of_complete.inter N.isClosed_orthogonal).completeSpace_coe

instance instCompleteM01 : CompleteSpace (m01 M N) :=
  (M.isClosed_orthogonal.inter isClosed_of_complete).completeSpace_coe

instance instCompleteM00 : CompleteSpace (m00 M N) :=
  (M.isClosed_orthogonal.inter N.isClosed_orthogonal).completeSpace_coe

instance instCompleteMGen : CompleteSpace (mGen M N) :=
  (m11 M N ⊔ m10 M N ⊔ m01 M N ⊔ m00 M N).isClosed_orthogonal.completeSpace_coe

omit [CompleteSpace H] [CompleteSpace N] in
theorem starProjection_left_eq_self_of_mem_m11 {x : H} (hx : x ∈ m11 M N) :
    M.starProjection x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx.1

omit [CompleteSpace H] [CompleteSpace M] in
theorem starProjection_right_eq_self_of_mem_m11 {x : H} (hx : x ∈ m11 M N) :
    N.starProjection x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx.2

omit [CompleteSpace H] [CompleteSpace N] in
theorem starProjection_left_eq_self_of_mem_m10 {x : H} (hx : x ∈ m10 M N) :
    M.starProjection x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx.1

omit [CompleteSpace H] [CompleteSpace M] in
theorem starProjection_right_eq_zero_of_mem_m10 {x : H} (hx : x ∈ m10 M N) :
    N.starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff N).mpr hx.2

omit [CompleteSpace H] [CompleteSpace N] in
theorem starProjection_left_eq_zero_of_mem_m01 {x : H} (hx : x ∈ m01 M N) :
    M.starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff M).mpr hx.1

omit [CompleteSpace H] [CompleteSpace M] in
theorem starProjection_right_eq_self_of_mem_m01 {x : H} (hx : x ∈ m01 M N) :
    N.starProjection x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx.2

omit [CompleteSpace H] [CompleteSpace N] in
theorem starProjection_left_eq_zero_of_mem_m00 {x : H} (hx : x ∈ m00 M N) :
    M.starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff M).mpr hx.1

omit [CompleteSpace H] [CompleteSpace M] in
theorem starProjection_right_eq_zero_of_mem_m00 {x : H} (hx : x ∈ m00 M N) :
    N.starProjection x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff N).mpr hx.2

omit [CompleteSpace H] [CompleteSpace M] [CompleteSpace N] in
private theorem mem_mGen_iff (x : H) :
    x ∈ mGen M N ↔
      (∀ u ∈ m11 M N, ⟪u, x⟫_ℂ = 0) ∧
      (∀ u ∈ m10 M N, ⟪u, x⟫_ℂ = 0) ∧
      (∀ u ∈ m01 M N, ⟪u, x⟫_ℂ = 0) ∧
      (∀ u ∈ m00 M N, ⟪u, x⟫_ℂ = 0) := by
  constructor
  · intro hx
    refine ⟨fun u hu => inner_eq_zero_m11_mGen M N hu hx,
      fun u hu => inner_eq_zero_m10_mGen M N hu hx,
      fun u hu => inner_eq_zero_m01_mGen M N hu hx,
      fun u hu => inner_eq_zero_m00_mGen M N hu hx⟩
  · rintro ⟨h11, h10, h01, h00⟩
    intro z hz
    rw [Submodule.mem_sup] at hz
    rcases hz with ⟨a, ha, f, hf, rfl⟩
    rw [Submodule.mem_sup] at ha
    rcases ha with ⟨b, hb, e, he, rfl⟩
    rw [Submodule.mem_sup] at hb
    rcases hb with ⟨c, hc, d, hd, rfl⟩
    simp only [inner_add_left]
    rw [h11 c hc, h10 d hd, h01 e he, h00 f hf]
    ring

omit [CompleteSpace H] [CompleteSpace N] in
/-- `M_gen` is invariant under `M.starProjection`. -/
theorem starProjection_mem_mGen_left {x : H} (hx : x ∈ mGen M N) :
    M.starProjection x ∈ mGen M N := by
  have hx' := (mem_mGen_iff M N x).mp hx
  rw [mem_mGen_iff]
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [← Submodule.inner_starProjection_left_eq_right M u x,
      starProjection_left_eq_self_of_mem_m11 M N hu]
    exact hx'.1 u hu
  · rw [← Submodule.inner_starProjection_left_eq_right M u x,
      starProjection_left_eq_self_of_mem_m10 M N hu]
    exact hx'.2.1 u hu
  · rw [← Submodule.inner_starProjection_left_eq_right M u x,
      starProjection_left_eq_zero_of_mem_m01 M N hu, inner_zero_left]
  · rw [← Submodule.inner_starProjection_left_eq_right M u x,
      starProjection_left_eq_zero_of_mem_m00 M N hu, inner_zero_left]

omit [CompleteSpace H] [CompleteSpace M] in
/-- `M_gen` is invariant under `N.starProjection`. -/
theorem starProjection_mem_mGen_right {x : H} (hx : x ∈ mGen M N) :
    N.starProjection x ∈ mGen M N := by
  have hx' := (mem_mGen_iff M N x).mp hx
  rw [mem_mGen_iff]
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
  · rw [← Submodule.inner_starProjection_left_eq_right N u x,
      starProjection_right_eq_self_of_mem_m11 M N hu]
    exact hx'.1 u hu
  · rw [← Submodule.inner_starProjection_left_eq_right N u x,
      starProjection_right_eq_zero_of_mem_m10 M N hu, inner_zero_left]
  · rw [← Submodule.inner_starProjection_left_eq_right N u x,
      starProjection_right_eq_self_of_mem_m01 M N hu]
    exact hx'.2.2.1 u hu
  · rw [← Submodule.inner_starProjection_left_eq_right N u x,
      starProjection_right_eq_zero_of_mem_m00 M N hu, inner_zero_left]

omit [CompleteSpace H] [CompleteSpace M] [CompleteSpace N] in
private theorem inner_left_sub_starProjection_eq_zero {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] (x u : H) (hu : u ∈ K) :
    ⟪u, x - K.starProjection x⟫_ℂ = 0 := by
  have h := Submodule.starProjection_inner_eq_zero x u hu
  simpa [inner_conj_symm] using congrArg (starRingEnd ℂ) h

/-- **Halmos Five-Way Orthogonal Decomposition:** every vector `x : H` decomposes uniquely as the
sum of its orthogonal projections onto `M₁₁`, `M₁₀`, `M₀₁`, `M₀₀`, and `M_gen`. -/
theorem halmos_five_way_decomp (x : H) :
    x = (m11 M N).starProjection x + (m10 M N).starProjection x +
      (m01 M N).starProjection x + (m00 M N).starProjection x + (mGen M N).starProjection x := by
  set p11 := (m11 M N).starProjection x
  set p10 := (m10 M N).starProjection x
  set p01 := (m01 M N).starProjection x
  set p00 := (m00 M N).starProjection x
  set s := p11 + p10 + p01 + p00
  have hsMem : s ∈ m11 M N ⊔ m10 M N ⊔ m01 M N ⊔ m00 M N :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.starProjection_apply_mem _ x))))
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.starProjection_apply_mem _ x)))))
      (Submodule.mem_sup_left (Submodule.mem_sup_right
        (Submodule.starProjection_apply_mem _ x))))
      (Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ x))
  have hDiffGen : x - s ∈ mGen M N := by
    rw [mem_mGen_iff]
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · have h1 := inner_left_sub_starProjection_eq_zero x u hu
      have h2 := inner_eq_zero_m11_m10 M N hu (Submodule.starProjection_apply_mem _ x)
      have h3 := inner_eq_zero_m11_m01 M N hu (Submodule.starProjection_apply_mem _ x)
      have h4 := inner_eq_zero_m11_m00 M N hu (Submodule.starProjection_apply_mem _ x)
      change ⟪u, x - p11⟫_ℂ = 0 at h1
      calc ⟪u, x - s⟫_ℂ = ⟪u, x - p11⟫_ℂ - ⟪u, p10⟫_ℂ - ⟪u, p01⟫_ℂ - ⟪u, p00⟫_ℂ := by
            simp only [s, inner_sub_right, inner_add_right]; ring
        _ = 0 := by rw [h1, h2, h3, h4]; ring
    · have h0 := inner_left_sub_starProjection_eq_zero x u hu
      have h1 : ⟪u, p11⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_eq_zero_m11_m10 M N (Submodule.starProjection_apply_mem _ x) hu, map_zero]
      have h3 := inner_eq_zero_m10_m01 M N hu (Submodule.starProjection_apply_mem _ x)
      have h4 := inner_eq_zero_m10_m00 M N hu (Submodule.starProjection_apply_mem _ x)
      change ⟪u, x - p10⟫_ℂ = 0 at h0
      calc ⟪u, x - s⟫_ℂ = ⟪u, x - p10⟫_ℂ - ⟪u, p11⟫_ℂ - ⟪u, p01⟫_ℂ - ⟪u, p00⟫_ℂ := by
            simp only [s, inner_sub_right, inner_add_right]; ring
        _ = 0 := by rw [h0, h1, h3, h4]; ring
    · have h0 := inner_left_sub_starProjection_eq_zero x u hu
      have h1 : ⟪u, p11⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_eq_zero_m11_m01 M N (Submodule.starProjection_apply_mem _ x) hu, map_zero]
      have h2 : ⟪u, p10⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_eq_zero_m10_m01 M N (Submodule.starProjection_apply_mem _ x) hu, map_zero]
      have h4 := inner_eq_zero_m01_m00 M N hu (Submodule.starProjection_apply_mem _ x)
      change ⟪u, x - p01⟫_ℂ = 0 at h0
      calc ⟪u, x - s⟫_ℂ = ⟪u, x - p01⟫_ℂ - ⟪u, p11⟫_ℂ - ⟪u, p10⟫_ℂ - ⟪u, p00⟫_ℂ := by
            simp only [s, inner_sub_right, inner_add_right]; ring
        _ = 0 := by rw [h0, h1, h2, h4]; ring
    · have h0 := inner_left_sub_starProjection_eq_zero x u hu
      have h1 : ⟪u, p11⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_eq_zero_m11_m00 M N (Submodule.starProjection_apply_mem _ x) hu, map_zero]
      have h2 : ⟪u, p10⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_eq_zero_m10_m00 M N (Submodule.starProjection_apply_mem _ x) hu, map_zero]
      have h3 : ⟪u, p01⟫_ℂ = 0 := by
        rw [← inner_conj_symm, inner_eq_zero_m01_m00 M N (Submodule.starProjection_apply_mem _ x) hu, map_zero]
      change ⟪u, x - p00⟫_ℂ = 0 at h0
      calc ⟪u, x - s⟫_ℂ = ⟪u, x - p00⟫_ℂ - ⟪u, p11⟫_ℂ - ⟪u, p10⟫_ℂ - ⟪u, p01⟫_ℂ := by
            simp only [s, inner_sub_right, inner_add_right]; ring
        _ = 0 := by rw [h0, h1, h2, h3]; ring
  have hPGen : (mGen M N).starProjection x = x - s :=
    Submodule.eq_starProjection_of_mem_orthogonal' hDiffGen
      ((m11 M N ⊔ m10 M N ⊔ m01 M N ⊔ m00 M N).le_orthogonal_orthogonal hsMem)
      (sub_add_cancel x s).symm
  rw [hPGen]
  abel

omit [CompleteSpace H] [CompleteSpace M] [CompleteSpace N] in
private theorem norm_sq_add_of_inner_eq_zero {a b : H} (h : ⟪a, b⟫_ℂ = 0) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) a b h

/-- **Halmos Five-Way Pythagorean Norm Identity.** -/
theorem halmos_five_way_norm_sq (x : H) :
    ‖x‖ ^ 2 = ‖(m11 M N).starProjection x‖ ^ 2 + ‖(m10 M N).starProjection x‖ ^ 2 +
      ‖(m01 M N).starProjection x‖ ^ 2 + ‖(m00 M N).starProjection x‖ ^ 2 +
      ‖(mGen M N).starProjection x‖ ^ 2 := by
  set p11 := (m11 M N).starProjection x
  set p10 := (m10 M N).starProjection x
  set p01 := (m01 M N).starProjection x
  set p00 := (m00 M N).starProjection x
  set pg := (mGen M N).starProjection x
  have h11 : p11 ∈ m11 M N := Submodule.starProjection_apply_mem _ x
  have h10 : p10 ∈ m10 M N := Submodule.starProjection_apply_mem _ x
  have h01 : p01 ∈ m01 M N := Submodule.starProjection_apply_mem _ x
  have h00 : p00 ∈ m00 M N := Submodule.starProjection_apply_mem _ x
  have hg : pg ∈ mGen M N := Submodule.starProjection_apply_mem _ x
  have ho1 : ⟪p11, p10⟫_ℂ = 0 := inner_eq_zero_m11_m10 M N h11 h10
  have ho2 : ⟪p11 + p10, p01⟫_ℂ = 0 := by
    rw [inner_add_left, inner_eq_zero_m11_m01 M N h11 h01, inner_eq_zero_m10_m01 M N h10 h01, add_zero]
  have ho3 : ⟪p11 + p10 + p01, p00⟫_ℂ = 0 := by
    simp only [inner_add_left]
    rw [inner_eq_zero_m11_m00 M N h11 h00, inner_eq_zero_m10_m00 M N h10 h00,
      inner_eq_zero_m01_m00 M N h01 h00]
    ring
  have ho4 : ⟪p11 + p10 + p01 + p00, pg⟫_ℂ = 0 := by
    simp only [inner_add_left]
    rw [inner_eq_zero_m11_mGen M N h11 hg, inner_eq_zero_m10_mGen M N h10 hg,
      inner_eq_zero_m01_mGen M N h01 hg, inner_eq_zero_m00_mGen M N h00 hg]
    ring
  conv_lhs => rw [halmos_five_way_decomp M N x]
  change ‖p11 + p10 + p01 + p00 + pg‖ ^ 2 = _
  rw [norm_sq_add_of_inner_eq_zero ho4, norm_sq_add_of_inner_eq_zero ho3,
    norm_sq_add_of_inner_eq_zero ho2, norm_sq_add_of_inner_eq_zero ho1]

/-- Restriction of `M` to the generic-position subspace `mGen M N`. -/
noncomputable def mGenLeft : Submodule ℂ (mGen M N) :=
  M.comap (mGen M N).subtype

/-- Restriction of `N` to the generic-position subspace `mGen M N`. -/
noncomputable def mGenRight : Submodule ℂ (mGen M N) :=
  N.comap (mGen M N).subtype

omit [CompleteSpace H] [CompleteSpace N] in
instance instCompleteMGenLeft : CompleteSpace (mGenLeft M N) :=
  (isClosed_of_complete.preimage continuous_subtype_val).completeSpace_coe

omit [CompleteSpace H] [CompleteSpace M] in
instance instCompleteMGenRight : CompleteSpace (mGenRight M N) :=
  (isClosed_of_complete.preimage continuous_subtype_val).completeSpace_coe

omit [CompleteSpace H] [CompleteSpace N] in
theorem mem_mGenLeft_orthogonal_iff (y : mGen M N) :
    y ∈ (mGenLeft M N)ᗮ ↔ (y : H) ∈ Mᗮ := by
  constructor
  · intro hy
    rw [← Submodule.starProjection_apply_eq_zero_iff M]
    have hZMem : M.starProjection (y : H) ∈ mGen M N :=
      starProjection_mem_mGen_left M N y.2
    let z : mGen M N := ⟨M.starProjection (y : H), hZMem⟩
    have hzLeft : z ∈ mGenLeft M N := Submodule.starProjection_apply_mem M (y : H)
    have h0 : ⟪z, y⟫_ℂ = 0 := hy z hzLeft
    have hNorm : ⟪M.starProjection (y : H), M.starProjection (y : H)⟫_ℂ = 0 := by
      calc ⟪M.starProjection (y : H), M.starProjection (y : H)⟫_ℂ
          = ⟪M.starProjection (y : H), (y : H)⟫_ℂ :=
              (Submodule.inner_starProjection_left_eq_right M (M.starProjection (y : H)) (y : H)).symm.trans (by
                rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem M (y : H))])
        _ = ⟪z, y⟫_ℂ := rfl
        _ = 0 := h0
    exact inner_self_eq_zero.mp hNorm
  · intro hy z hz
    exact hy (z : H) hz

omit [CompleteSpace H] [CompleteSpace M] in
theorem mem_mGenRight_orthogonal_iff (y : mGen M N) :
    y ∈ (mGenRight M N)ᗮ ↔ (y : H) ∈ Nᗮ := by
  constructor
  · intro hy
    rw [← Submodule.starProjection_apply_eq_zero_iff N]
    have hZMem : N.starProjection (y : H) ∈ mGen M N :=
      starProjection_mem_mGen_right M N y.2
    let z : mGen M N := ⟨N.starProjection (y : H), hZMem⟩
    have hzRight : z ∈ mGenRight M N := Submodule.starProjection_apply_mem N (y : H)
    have h0 : ⟪z, y⟫_ℂ = 0 := hy z hzRight
    have hNorm : ⟪N.starProjection (y : H), N.starProjection (y : H)⟫_ℂ = 0 := by
      calc ⟪N.starProjection (y : H), N.starProjection (y : H)⟫_ℂ
          = ⟪N.starProjection (y : H), (y : H)⟫_ℂ :=
              (Submodule.inner_starProjection_left_eq_right N (N.starProjection (y : H)) (y : H)).symm.trans (by
                rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem N (y : H))])
        _ = ⟪z, y⟫_ℂ := rfl
        _ = 0 := h0
    exact inner_self_eq_zero.mp hNorm
  · intro hy z hz
    exact hy (z : H) hz

omit [CompleteSpace H] [CompleteSpace M] [CompleteSpace N] in
private theorem eq_zero_of_mem_mGen_of_mem_inf {y : mGen M N}
    (h1 : (y : H) ∈ m11 M N ∨ (y : H) ∈ m10 M N ∨ (y : H) ∈ m01 M N ∨ (y : H) ∈ m00 M N) :
    y = 0 := by
  have hOrth : ⟪(y : H), (y : H)⟫_ℂ = 0 := by
    rcases h1 with h | h | h | h
    · exact inner_eq_zero_m11_mGen M N h y.2
    · exact inner_eq_zero_m10_mGen M N h y.2
    · exact inner_eq_zero_m01_mGen M N h y.2
    · exact inner_eq_zero_m00_mGen M N h y.2
  exact Subtype.ext (inner_self_eq_zero.mp hOrth)

omit [CompleteSpace H] in
/-- The pair `(mGenLeft M N, mGenRight M N)` inside `mGen M N` is in generic position. -/
theorem isGenericPosition_mGen :
    IsGenericPosition (mGenLeft M N) (mGenRight M N) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [eq_bot_iff] <;> intro y hy
  · rw [Submodule.mem_bot]
    exact eq_zero_of_mem_mGen_of_mem_inf M N (Or.inl ⟨hy.1, hy.2⟩)
  · rw [Submodule.mem_bot]
    exact eq_zero_of_mem_mGen_of_mem_inf M N
      (Or.inr (Or.inl ⟨hy.1, (mem_mGenRight_orthogonal_iff M N y).mp hy.2⟩))
  · rw [Submodule.mem_bot]
    exact eq_zero_of_mem_mGen_of_mem_inf M N
      (Or.inr (Or.inr (Or.inl ⟨(mem_mGenLeft_orthogonal_iff M N y).mp hy.1, hy.2⟩)))
  · rw [Submodule.mem_bot]
    exact eq_zero_of_mem_mGen_of_mem_inf M N
      (Or.inr (Or.inr (Or.inr ⟨(mem_mGenLeft_orthogonal_iff M N y).mp hy.1,
        (mem_mGenRight_orthogonal_iff M N y).mp hy.2⟩)))

end CornerProjections

end FiveWayDecomposition

/-! ### 2. Halmos Unitary Equivalence in Generic Position -/

section HalmosGenericUnitary

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (M N : Submodule ℂ H) [CompleteSpace M] [CompleteSpace N]

private theorem prodL2_ext' {E : Type u} [NormedAddCommGroup E]
    {p q : WithLp 2 (E × E)}
    (h1 : (WithLp.ofLp p).1 = (WithLp.ofLp q).1)
    (h2 : (WithLp.ofLp p).2 = (WithLp.ofLp q).2) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- Compression `P_M P_N|_M : M →L[ℂ] M`. -/
noncomputable def halmosComp : M →L[ℂ] M :=
  M.orthogonalProjectionOnto.comp (N.starProjection.comp M.subtypeL)

omit [CompleteSpace H] in
@[simp]
theorem halmosComp_apply (x : M) :
    halmosComp M N x = M.orthogonalProjectionOnto (N.starProjection (x : H)) :=
  rfl

omit [CompleteSpace H] in
theorem coe_halmosComp_apply (x : M) :
    ((halmosComp M N x : M) : H) = M.starProjection (N.starProjection (x : H)) :=
  rfl

omit [CompleteSpace H] in
theorem inner_halmosComp_eq (x y : M) :
    ⟪halmosComp M N x, y⟫_ℂ = ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ := by
  calc
    ⟪halmosComp M N x, y⟫_ℂ
        = ⟪M.starProjection (N.starProjection (x : H)), (y : H)⟫_ℂ := rfl
    _ = ⟪N.starProjection (x : H), M.starProjection (y : H)⟫_ℂ :=
          Submodule.inner_starProjection_left_eq_right M (N.starProjection (x : H)) (y : H)
    _ = ⟪N.starProjection (x : H), (y : H)⟫_ℂ := by
          rw [Submodule.starProjection_eq_self_iff.mpr y.2]
    _ = ⟪N.starProjection (N.starProjection (x : H)), (y : H)⟫_ℂ := by
          rw [Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem N (x : H))]
    _ = ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ :=
          Submodule.inner_starProjection_left_eq_right N (N.starProjection (x : H)) (y : H)

omit [CompleteSpace H] in
theorem halmosComp_isSelfAdjoint : IsSelfAdjoint (halmosComp M N) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y : M => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  calc
    ⟪halmosComp M N y, x⟫_ℂ
        = ⟪N.starProjection (y : H), N.starProjection (x : H)⟫_ℂ := inner_halmosComp_eq M N y x
    _ = star ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ := (inner_conj_symm _ _).symm
    _ = star ⟪halmosComp M N x, y⟫_ℂ := by rw [inner_halmosComp_eq M N x y]
    _ = ⟪y, halmosComp M N x⟫_ℂ := inner_conj_symm _ _

omit [CompleteSpace H] in
theorem halmosComp_nonneg : 0 ≤ halmosComp M N := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hEq : ⟪halmosComp M N x, x⟫_ℂ = ((‖N.starProjection (x : H)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_halmosComp_eq M N x x, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hEq, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

omit [CompleteSpace H] in
theorem one_sub_halmosComp_nonneg : 0 ≤ 1 - halmosComp M N := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hEq :
      ⟪(1 - halmosComp M N) x, x⟫_ℂ = ((‖(x : H) - N.starProjection (x : H)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_halmosComp_eq M N x x]
    have hPyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (x : H) N
    have h1 : ⟪x, x⟫_ℂ = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪(x : H), (x : H)⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h2 : ⟪N.starProjection (x : H), N.starProjection (x : H)⟫_ℂ =
        ((‖N.starProjection (x : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have h3 : ‖(x : H) - N.starProjection (x : H)‖ = ‖Nᗮ.starProjection (x : H)‖ := by
      rw [Submodule.starProjection_orthogonal_val]
    have h4 : ‖(x : H)‖ ^ 2 - ‖N.starProjection (x : H)‖ ^ 2 =
        ‖Nᗮ.starProjection (x : H)‖ ^ 2 := by
      linarith
    rw [h1, h2, h3, ← Complex.ofReal_sub, h4]
  rw [hEq, RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

/-- Positive contraction `C := √(P_M P_N|_M) : M →L[ℂ] M`. -/
noncomputable def halmosC : M →L[ℂ] M :=
  opSqrt (halmosComp M N)

/-- Positive contraction `S := √(1 - P_M P_N|_M) : M →L[ℂ] M`. -/
noncomputable def halmosS : M →L[ℂ] M :=
  opSqrt (1 - halmosComp M N)

omit [CompleteSpace H] in
theorem halmosC_nonneg : 0 ≤ halmosC M N :=
  opSqrt_nonneg _

omit [CompleteSpace H] in
theorem halmosS_nonneg : 0 ≤ halmosS M N :=
  opSqrt_nonneg _

omit [CompleteSpace H] in
theorem halmosC_isSelfAdjoint : IsSelfAdjoint (halmosC M N) :=
  opSqrt_isSelfAdjoint _

omit [CompleteSpace H] in
theorem halmosS_isSelfAdjoint : IsSelfAdjoint (halmosS M N) :=
  opSqrt_isSelfAdjoint _

omit [CompleteSpace H] in
theorem halmosC_mul_self : halmosC M N * halmosC M N = halmosComp M N :=
  opSqrt_mul_self (halmosComp_nonneg M N)

omit [CompleteSpace H] in
theorem halmosS_mul_self : halmosS M N * halmosS M N = 1 - halmosComp M N :=
  opSqrt_mul_self (one_sub_halmosComp_nonneg M N)

omit [CompleteSpace H] in
theorem halmosC_sq_add_halmosS_sq :
    halmosC M N * halmosC M N + halmosS M N * halmosS M N = 1 := by
  rw [halmosC_mul_self M N, halmosS_mul_self M N, add_sub_cancel]

omit [CompleteSpace H] in
/-- `C` and `S` commute because both lie in the functional calculus of `P_M P_N|_M`. -/
theorem halmosC_mul_halmosS_comm :
    halmosC M N * halmosS M N = halmosS M N * halmosC M N :=
  opSqrt_comm_one_sub (halmosComp_nonneg M N) (one_sub_halmosComp_nonneg M N)

/-- Off-diagonal projection `P_{Mᗮ} P_N|_M : M →L[ℂ] Mᗮ`. -/
noncomputable def halmosOffDiag : M →L[ℂ] Mᗮ :=
  Mᗮ.orthogonalProjectionOnto.comp (N.starProjection.comp M.subtypeL)

omit [CompleteSpace H] in
@[simp]
theorem halmosOffDiag_apply (x : M) :
    halmosOffDiag M N x = Mᗮ.orthogonalProjectionOnto (N.starProjection (x : H)) :=
  rfl

omit [CompleteSpace H] in
theorem inner_halmosOffDiag (x y : M) :
    ⟪halmosOffDiag M N x, halmosOffDiag M N y⟫_ℂ =
      ⟪(halmosC M N * halmosS M N) x, (halmosC M N * halmosS M N) y⟫_ℂ := by
  have hSplit :
      N.starProjection (x : H) =
        ((halmosComp M N x : M) : H) + ((halmosOffDiag M N x : Mᗮ) : H) := by
    change N.starProjection (x : H) =
      M.starProjection (N.starProjection (x : H)) + Mᗮ.starProjection (N.starProjection (x : H))
    rw [Submodule.starProjection_orthogonal_val]
    abel
  have hOrth : ⟪((halmosComp M N x : M) : H), ((halmosOffDiag M N y : Mᗮ) : H)⟫_ℂ = 0 :=
    (halmosOffDiag M N y).2 _ (halmosComp M N x).2
  have hInner1 :
      ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ =
        ⟪halmosComp M N x, halmosComp M N y⟫_ℂ + ⟪halmosOffDiag M N x, halmosOffDiag M N y⟫_ℂ := by
    have hSplitY :
        N.starProjection (y : H) =
          ((halmosComp M N y : M) : H) + ((halmosOffDiag M N y : Mᗮ) : H) := by
      change N.starProjection (y : H) =
        M.starProjection (N.starProjection (y : H)) + Mᗮ.starProjection (N.starProjection (y : H))
      rw [Submodule.starProjection_orthogonal_val]
      abel
    have hOrth2 : ⟪((halmosOffDiag M N x : Mᗮ) : H), ((halmosComp M N y : M) : H)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (halmosOffDiag M N x).2 _ (halmosComp M N y).2, map_zero]
    calc
      ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ
          = ⟪((halmosComp M N x : M) : H) + ((halmosOffDiag M N x : Mᗮ) : H),
              ((halmosComp M N y : M) : H) + ((halmosOffDiag M N y : Mᗮ) : H)⟫_ℂ := by
                rw [← hSplit, ← hSplitY]
      _ = ⟪((halmosComp M N x : M) : H), ((halmosComp M N y : M) : H)⟫_ℂ +
            ⟪((halmosComp M N x : M) : H), ((halmosOffDiag M N y : Mᗮ) : H)⟫_ℂ +
            (⟪((halmosOffDiag M N x : Mᗮ) : H), ((halmosComp M N y : M) : H)⟫_ℂ +
              ⟪((halmosOffDiag M N x : Mᗮ) : H), ((halmosOffDiag M N y : Mᗮ) : H)⟫_ℂ) := by
                simp only [inner_add_left, inner_add_right]
                ring
      _ = ⟪halmosComp M N x, halmosComp M N y⟫_ℂ + ⟪halmosOffDiag M N x, halmosOffDiag M N y⟫_ℂ := by
            rw [hOrth, hOrth2]
            change ⟪halmosComp M N x, halmosComp M N y⟫_ℂ + 0 +
              (0 + ⟪halmosOffDiag M N x, halmosOffDiag M N y⟫_ℂ) = _
            ring
  have hAdjComp : ContinuousLinearMap.adjoint (halmosComp M N) = halmosComp M N := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (halmosComp_isSelfAdjoint M N).star_eq
  have hAdjCS : ContinuousLinearMap.adjoint (halmosC M N * halmosS M N) = halmosC M N * halmosS M N := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, (halmosS_isSelfAdjoint M N).star_eq,
      (halmosC_isSelfAdjoint M N).star_eq, halmosC_mul_halmosS_comm M N]
  have hLHS :
      ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ - ⟪halmosComp M N x, halmosComp M N y⟫_ℂ =
        ⟪halmosComp M N x, y⟫_ℂ - ⟪(halmosComp M N * halmosComp M N) x, y⟫_ℂ := by
    rw [inner_halmosComp_eq M N x y]
    have h2 : ⟪halmosComp M N x, halmosComp M N y⟫_ℂ = ⟪(halmosComp M N * halmosComp M N) x, y⟫_ℂ := by
      calc ⟪halmosComp M N x, halmosComp M N y⟫_ℂ
          = ⟪halmosComp M N x, ContinuousLinearMap.adjoint (halmosComp M N) y⟫_ℂ := by rw [hAdjComp]
        _ = ⟪halmosComp M N (halmosComp M N x), y⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right (halmosComp M N) (halmosComp M N x) y
        _ = ⟪(halmosComp M N * halmosComp M N) x, y⟫_ℂ := rfl
    rw [h2]
  have hRHS :
      ⟪(halmosC M N * halmosS M N) x, (halmosC M N * halmosS M N) y⟫_ℂ =
        ⟪halmosComp M N x, y⟫_ℂ - ⟪(halmosComp M N * halmosComp M N) x, y⟫_ℂ := by
    have hCSSq :
        (halmosC M N * halmosS M N) * (halmosC M N * halmosS M N) =
          halmosComp M N - halmosComp M N * halmosComp M N := by
      calc
        (halmosC M N * halmosS M N) * (halmosC M N * halmosS M N)
            = halmosC M N * (halmosS M N * halmosC M N) * halmosS M N := by simp only [mul_assoc]
        _ = halmosC M N * (halmosC M N * halmosS M N) * halmosS M N := by
              rw [← halmosC_mul_halmosS_comm M N]
        _ = (halmosC M N * halmosC M N) * (halmosS M N * halmosS M N) := by simp only [mul_assoc]
        _ = halmosComp M N * (1 - halmosComp M N) := by
              rw [halmosC_mul_self M N, halmosS_mul_self M N]
        _ = halmosComp M N * 1 - halmosComp M N * halmosComp M N := mul_sub _ _ _
        _ = halmosComp M N - halmosComp M N * halmosComp M N := by rw [mul_one]
    calc
      ⟪(halmosC M N * halmosS M N) x, (halmosC M N * halmosS M N) y⟫_ℂ
          = ⟪(halmosC M N * halmosS M N) x,
              ContinuousLinearMap.adjoint (halmosC M N * halmosS M N) y⟫_ℂ := by rw [hAdjCS]
      _ = ⟪((halmosC M N * halmosS M N) * (halmosC M N * halmosS M N)) x, y⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_right (halmosC M N * halmosS M N) _ y
      _ = ⟪(halmosComp M N - halmosComp M N * halmosComp M N) x, y⟫_ℂ := by rw [hCSSq]
      _ = ⟪halmosComp M N x, y⟫_ℂ - ⟪(halmosComp M N * halmosComp M N) x, y⟫_ℂ := by
            rw [sub_apply, inner_sub_left]
  calc
    ⟪halmosOffDiag M N x, halmosOffDiag M N y⟫_ℂ
        = ⟪N.starProjection (x : H), N.starProjection (y : H)⟫_ℂ -
            ⟪halmosComp M N x, halmosComp M N y⟫_ℂ := eq_sub_of_add_eq' hInner1.symm
    _ = ⟪halmosComp M N x, y⟫_ℂ - ⟪(halmosComp M N * halmosComp M N) x, y⟫_ℂ := hLHS
    _ = ⟪(halmosC M N * halmosS M N) x, (halmosC M N * halmosS M N) y⟫_ℂ := hRHS.symm

omit [CompleteSpace H] in
theorem norm_halmosOffDiag_eq_norm_CS (x : M) :
    ‖halmosOffDiag M N x‖ = ‖(halmosC M N * halmosS M N) x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact congrArg RCLike.re (inner_halmosOffDiag M N x x)

section GenericPositionMaps

variable {M N}
variable (hGen : IsGenericPosition M N)
include hGen

omit [CompleteSpace H] in
theorem halmosComp_injective : Function.Injective (halmosComp M N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hNorm : ⟪halmosComp M N x, x⟫_ℂ = 0 := by rw [hx, inner_zero_left]
  rw [inner_halmosComp_eq M N x x] at hNorm
  have hNx : N.starProjection (x : H) = 0 := inner_self_eq_zero.mp hNorm
  have hxNOrth : (x : H) ∈ Nᗮ := (Submodule.starProjection_apply_eq_zero_iff N).mp hNx
  have hxInf : (x : H) ∈ M ⊓ Nᗮ := ⟨x.2, hxNOrth⟩
  rw [hGen.2.1, Submodule.mem_bot] at hxInf
  exact Subtype.ext hxInf

omit [CompleteSpace H] in
theorem one_sub_halmosComp_injective :
    Function.Injective ((1 : M →L[ℂ] M) - halmosComp M N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hDiff : ‖(x : H) - N.starProjection (x : H)‖ ^ 2 = 0 := by
    have h0 : ⟪((1 : M →L[ℂ] M) - halmosComp M N) x, x⟫_ℂ = 0 := by rw [hx, inner_zero_left]
    have hEq :
        ⟪((1 : M →L[ℂ] M) - halmosComp M N) x, x⟫_ℂ =
          ((‖(x : H) - N.starProjection (x : H)‖ ^ 2 : ℝ) : ℂ) := by
      rw [sub_apply, one_apply_eq_self, inner_sub_left, inner_halmosComp_eq M N x x]
      have hPyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (x : H) N
      have ha : ⟪x, x⟫_ℂ = ((‖(x : H)‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪(x : H), (x : H)⟫_ℂ = _
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hb : ⟪N.starProjection (x : H), N.starProjection (x : H)⟫_ℂ =
          ((‖N.starProjection (x : H)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have hc : ‖(x : H) - N.starProjection (x : H)‖ = ‖Nᗮ.starProjection (x : H)‖ := by
        rw [Submodule.starProjection_orthogonal_val]
      have hd : ‖(x : H)‖ ^ 2 - ‖N.starProjection (x : H)‖ ^ 2 = ‖Nᗮ.starProjection (x : H)‖ ^ 2 := by
        linarith
      rw [ha, hb, hc, ← Complex.ofReal_sub, hd]
    rw [hEq] at h0
    exact_mod_cast h0
  have hNx : N.starProjection (x : H) = (x : H) :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hDiff))).symm
  have hxN : (x : H) ∈ N := (Submodule.starProjection_eq_self_iff).mp hNx
  have hxInf : (x : H) ∈ M ⊓ N := ⟨x.2, hxN⟩
  rw [hGen.1, Submodule.mem_bot] at hxInf
  exact Subtype.ext hxInf

omit [CompleteSpace H] in
theorem halmosC_injective : Function.Injective (halmosC M N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : halmosComp M N x = 0 := by
    rw [← halmosC_mul_self M N]
    change halmosC M N (halmosC M N x) = 0
    rw [hx, map_zero]
  exact (injective_iff_map_eq_zero _).mp (halmosComp_injective hGen) x h0

omit [CompleteSpace H] in
theorem halmosS_injective : Function.Injective (halmosS M N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : ((1 : M →L[ℂ] M) - halmosComp M N) x = 0 := by
    rw [← halmosS_mul_self M N]
    change halmosS M N (halmosS M N x) = 0
    rw [hx, map_zero]
  exact (injective_iff_map_eq_zero _).mp (one_sub_halmosComp_injective hGen) x h0

omit [CompleteSpace H] in
theorem halmosCS_injective : Function.Injective (halmosC M N * halmosS M N) :=
  (halmosC_injective hGen).comp (halmosS_injective hGen)

omit [CompleteSpace H] in
theorem halmosCS_denseRange : DenseRange (halmosC M N * halmosS M N) := by
  have hSA : IsSelfAdjoint (halmosC M N * halmosS M N) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    change ContinuousLinearMap.adjoint ((halmosC M N).comp (halmosS M N)) =
      (halmosC M N).comp (halmosS M N)
    rw [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, (halmosS_isSelfAdjoint M N).star_eq,
      (halmosC_isSelfAdjoint M N).star_eq]
    exact (halmosC_mul_halmosS_comm M N).symm
  exact denseRange_of_selfAdjoint_injective hSA (halmosCS_injective hGen)

theorem halmosOffDiag_denseRange : DenseRange (halmosOffDiag M N) := by
  have hBot : (LinearMap.range (halmosOffDiag M N).toLinearMap)ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    have hNyM : N.starProjection (y : H) ∈ Mᗮ := by
      intro x hx
      let xm : M := ⟨x, hx⟩
      have hOrth : ⟪halmosOffDiag M N xm, y⟫_ℂ = 0 := hy (halmosOffDiag M N xm) ⟨xm, rfl⟩
      have hSplit :
          N.starProjection x =
            ((halmosComp M N xm : M) : H) + ((halmosOffDiag M N xm : Mᗮ) : H) := by
        change N.starProjection x =
          M.starProjection (N.starProjection x) + Mᗮ.starProjection (N.starProjection x)
        rw [Submodule.starProjection_orthogonal_val]
        abel
      have hOrth1 : ⟪((halmosComp M N xm : M) : H), (y : H)⟫_ℂ = 0 :=
        y.2 _ (halmosComp M N xm).2
      have hOrth2 : ⟪((halmosOffDiag M N xm : Mᗮ) : H), (y : H)⟫_ℂ = 0 := hOrth
      calc
        ⟪x, N.starProjection (y : H)⟫_ℂ
            = ⟪N.starProjection x, (y : H)⟫_ℂ :=
                (Submodule.inner_starProjection_left_eq_right N x (y : H)).symm
        _ = 0 := by rw [hSplit, inner_add_left, hOrth1, hOrth2, add_zero]
    exact Subtype.ext <| by
      have hNyBot : N.starProjection (y : H) ∈ Mᗮ ⊓ N :=
        ⟨hNyM, Submodule.starProjection_apply_mem N (y : H)⟩
      rw [hGen.2.2.1, Submodule.mem_bot] at hNyBot
      have hyNOrth : (y : H) ∈ Nᗮ := (Submodule.starProjection_apply_eq_zero_iff N).mp hNyBot
      have hyBot : (y : H) ∈ Mᗮ ⊓ Nᗮ := ⟨y.2, hyNOrth⟩
      rw [hGen.2.2.2, Submodule.mem_bot] at hyBot
      exact hyBot
  have hTop : (LinearMap.range (halmosOffDiag M N).toLinearMap).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, hBot, Submodule.bot_orthogonal_eq_top]
  intro z
  have hz : z ∈ ((LinearMap.range (halmosOffDiag M N).toLinearMap).topologicalClosure : Set Mᗮ) := by
    rw [hTop]
    trivial
  exact hz

/-- Canonical Halmos unitary `U : M ≃ₗᵢ[ℂ] Mᗮ` extending `(C S) x ↦ P_{Mᗮ} (P_N x)`. -/
noncomputable def halmosOrthoEquiv : M ≃ₗᵢ[ℂ] Mᗮ :=
  (LinearEquiv.refl ℂ M).extendOfIsometry
    (halmosC M N * halmosS M N).toLinearMap
    (halmosOffDiag M N).toLinearMap
    (halmosCS_denseRange hGen)
    (halmosOffDiag_denseRange hGen)
    (fun x => norm_halmosOffDiag_eq_norm_CS M N x)

@[simp]
theorem halmosOrthoEquiv_apply_CS (x : M) :
    halmosOrthoEquiv hGen ((halmosC M N * halmosS M N) x) = halmosOffDiag M N x :=
  LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ M)
    (halmosC M N * halmosS M N).toLinearMap
    (halmosOffDiag M N).toLinearMap
    (halmosCS_denseRange hGen)
    (halmosOffDiag_denseRange hGen)
    (fun x => norm_halmosOffDiag_eq_norm_CS M N x)
    x

@[simp]
theorem halmosOrthoEquiv_symm_offDiag (x : M) :
    (halmosOrthoEquiv hGen).symm (halmosOffDiag M N x) = (halmosC M N * halmosS M N) x :=
  LinearEquiv.extendOfIsometry_symm_eq (LinearEquiv.refl ℂ M)
    (halmosC M N * halmosS M N).toLinearMap
    (halmosOffDiag M N).toLinearMap
    (halmosCS_denseRange hGen)
    (halmosOffDiag_denseRange hGen)
    (fun x => norm_halmosOffDiag_eq_norm_CS M N x)
    x

/-- **Halmos Total Unitary Equivalence `H ≃ₗᵢ[ℂ] M ⊕₂ M`** sending `z ↦ (P_M z, U⁻¹ P_{Mᗮ} z)`. -/
noncomputable def halmosEquiv : H ≃ₗᵢ[ℂ] WithLp 2 (M × M) where
  toFun z := WithLp.toLp 2 (M.orthogonalProjectionOnto z,
    (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z))
  invFun p := ((WithLp.ofLp p).1 : H) + ((halmosOrthoEquiv hGen (WithLp.ofLp p).2 : Mᗮ) : H)
  map_add' z w := prodL2_ext'
    (by
      rw [WithLp.ofLp_add]
      exact map_add _ z w)
    (by
      rw [WithLp.ofLp_add]
      change (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto (z + w)) =
        (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z) +
          (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto w)
      rw [map_add, map_add])
  map_smul' c z := prodL2_ext'
    (by
      rw [WithLp.ofLp_smul]
      exact map_smul _ c z)
    (by
      rw [WithLp.ofLp_smul]
      change (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto (c • z)) =
        c • (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z)
      rw [map_smul, map_smul])
  left_inv z := by
    have h1 : (M.orthogonalProjectionOnto z : H) = M.starProjection z := rfl
    have h2 :
        ((halmosOrthoEquiv hGen ((halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z)) : Mᗮ) : H) =
          Mᗮ.starProjection z := by
      rw [LinearIsometryEquiv.apply_symm_apply]
      rfl
    change (M.orthogonalProjectionOnto z : H) +
      ((halmosOrthoEquiv hGen ((halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z)) : Mᗮ) : H) = z
    rw [h1, h2, Submodule.starProjection_orthogonal_val]
    exact add_sub_cancel (M.starProjection z) z
  right_inv p := by
    set x := (WithLp.ofLp p).1
    set y := (WithLp.ofLp p).2
    set u : Mᗮ := halmosOrthoEquiv hGen y
    have hLeft : M.orthogonalProjectionOnto ((x : H) + (u : H)) = x := by
      rw [map_add]
      have hx1 : M.orthogonalProjectionOnto (x : H) = x :=
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.2)
      have hu1 : M.orthogonalProjectionOnto (u : H) = 0 :=
        Subtype.ext ((Submodule.starProjection_apply_eq_zero_iff M).mpr u.2)
      rw [hx1, hu1, add_zero]
    have hRight : Mᗮ.orthogonalProjectionOnto ((x : H) + (u : H)) = u := by
      rw [map_add]
      have hx2 : Mᗮ.orthogonalProjectionOnto (x : H) = 0 :=
        Subtype.ext ((Submodule.starProjection_apply_eq_zero_iff Mᗮ).mpr
          (M.le_orthogonal_orthogonal x.2))
      have hu2 : Mᗮ.orthogonalProjectionOnto (u : H) = u :=
        Subtype.ext (Submodule.starProjection_eq_self_iff.mpr u.2)
      rw [hx2, hu2, zero_add]
    refine prodL2_ext' ?_ ?_
    · exact hLeft
    · simp only [LinearIsometryEquiv.symm_apply_eq]
      exact hRight.symm ▸ rfl
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖M.orthogonalProjectionOnto z‖ = ‖M.starProjection z‖ := rfl
    have h2 :
        ‖(halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z)‖ =
          ‖Mᗮ.starProjection z‖ := by
      rw [LinearIsometryEquiv.norm_map]
      rfl
    change ‖M.orthogonalProjectionOnto z‖ ^ 2 +
      ‖(halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto z)‖ ^ 2 = ‖z‖ ^ 2
    rw [h1, h2]
    exact (Submodule.norm_sq_eq_add_norm_sq_starProjection z M).symm

@[simp]
theorem halmosEquiv_symm_apply (x y : M) :
    (halmosEquiv hGen).symm (WithLp.toLp 2 (x, y)) =
      (x : H) + ((halmosOrthoEquiv hGen y : Mᗮ) : H) :=
  rfl

/-- **Halmos Block Form of `P_M`:** under `halmosEquiv`, `P_M` is `diag(1, 0)`. -/
theorem halmosEquiv_starProjection_left (x y : M) :
    halmosEquiv hGen (M.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y)))) =
      WithLp.toLp 2 (x, (0 : M)) := by
  have hProj :
      M.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) = (x : H) := by
    rw [halmosEquiv_symm_apply, map_add, Submodule.starProjection_eq_self_iff.mpr x.2,
      (Submodule.starProjection_apply_eq_zero_iff M).mpr (halmosOrthoEquiv hGen y).2, add_zero]
  rw [hProj]
  refine prodL2_ext' ?_ ?_
  · exact Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.2)
  · change (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto (x : H)) = 0
    have h0 : Mᗮ.orthogonalProjectionOnto (x : H) = 0 :=
      Subtype.ext ((Submodule.starProjection_apply_eq_zero_iff Mᗮ).mpr (M.le_orthogonal_orthogonal x.2))
    rw [h0, map_zero]

private theorem comp_proj_ortho_eq_CS (y : M) :
    M.orthogonalProjectionOnto (N.starProjection ((halmosOrthoEquiv hGen y : Mᗮ) : H)) =
      (halmosC M N * halmosS M N) y := by
  have hDense : DenseRange (halmosC M N * halmosS M N) := halmosCS_denseRange hGen
  have hOnCS : ∀ w : M,
      M.orthogonalProjectionOnto
          (N.starProjection ((halmosOrthoEquiv hGen ((halmosC M N * halmosS M N) w) : Mᗮ) : H)) =
        (halmosC M N * halmosS M N) ((halmosC M N * halmosS M N) w) := by
    intro w
    rw [halmosOrthoEquiv_apply_CS hGen w]
    have hSplit :
        N.starProjection (w : H) =
          ((halmosComp M N w : M) : H) + ((halmosOffDiag M N w : Mᗮ) : H) := by
      change N.starProjection (w : H) =
        M.starProjection (N.starProjection (w : H)) + Mᗮ.starProjection (N.starProjection (w : H))
      rw [Submodule.starProjection_orthogonal_val]
      abel
    have hN2 : N.starProjection (N.starProjection (w : H)) = N.starProjection (w : H) :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem N (w : H))
    have hSum :
        halmosComp M N (halmosComp M N w) +
            M.orthogonalProjectionOnto (N.starProjection ((halmosOffDiag M N w : Mᗮ) : H)) =
          halmosComp M N w := by
      change M.orthogonalProjectionOnto (N.starProjection ((halmosComp M N w : M) : H)) +
          M.orthogonalProjectionOnto (N.starProjection ((halmosOffDiag M N w : Mᗮ) : H)) =
        M.orthogonalProjectionOnto (N.starProjection (w : H))
      rw [← map_add, ← map_add, ← hSplit, hN2]
    have hSub :
        M.orthogonalProjectionOnto (N.starProjection ((halmosOffDiag M N w : Mᗮ) : H)) =
          (halmosComp M N - halmosComp M N * halmosComp M N) w := by
      rw [sub_apply]
      exact eq_sub_of_add_eq' hSum
    have hCSSq :
        (halmosC M N * halmosS M N) * (halmosC M N * halmosS M N) =
          halmosComp M N - halmosComp M N * halmosComp M N := by
      calc
        (halmosC M N * halmosS M N) * (halmosC M N * halmosS M N)
            = halmosC M N * (halmosS M N * halmosC M N) * halmosS M N := by simp only [mul_assoc]
        _ = halmosC M N * (halmosC M N * halmosS M N) * halmosS M N := by
              rw [← halmosC_mul_halmosS_comm M N]
        _ = (halmosC M N * halmosC M N) * (halmosS M N * halmosS M N) := by simp only [mul_assoc]
        _ = halmosComp M N * (1 - halmosComp M N) := by
              rw [halmosC_mul_self M N, halmosS_mul_self M N]
        _ = halmosComp M N * 1 - halmosComp M N * halmosComp M N := mul_sub _ _ _
        _ = halmosComp M N - halmosComp M N * halmosComp M N := by rw [mul_one]
    rw [hSub, ← hCSSq]
    rfl
  refine hDense.induction ?_ (isClosed_eq ?_ ?_) y
  · rintro _ ⟨w, rfl⟩
    exact hOnCS w
  · exact M.orthogonalProjectionOnto.continuous.comp
      (N.starProjection.continuous.comp ((Submodule.subtypeL Mᗮ).continuous.comp
        (halmosOrthoEquiv hGen).continuous))
  · exact (halmosC M N * halmosS M N).continuous

private theorem ortho_proj_ortho_eq_SS (y : M) :
    Mᗮ.orthogonalProjectionOnto (N.starProjection ((halmosOrthoEquiv hGen y : Mᗮ) : H)) =
      halmosOrthoEquiv hGen ((halmosS M N * halmosS M N) y) := by
  have hDense : DenseRange (halmosC M N * halmosS M N) := halmosCS_denseRange hGen
  have hOnCS : ∀ w : M,
      Mᗮ.orthogonalProjectionOnto
          (N.starProjection ((halmosOrthoEquiv hGen ((halmosC M N * halmosS M N) w) : Mᗮ) : H)) =
        halmosOrthoEquiv hGen ((halmosS M N * halmosS M N) ((halmosC M N * halmosS M N) w)) := by
    intro w
    rw [halmosOrthoEquiv_apply_CS hGen w]
    have hSplit :
        N.starProjection (w : H) =
          ((halmosComp M N w : M) : H) + ((halmosOffDiag M N w : Mᗮ) : H) := by
      change N.starProjection (w : H) =
        M.starProjection (N.starProjection (w : H)) + Mᗮ.starProjection (N.starProjection (w : H))
      rw [Submodule.starProjection_orthogonal_val]
      abel
    have hN2 : N.starProjection (N.starProjection (w : H)) = N.starProjection (w : H) :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem N (w : H))
    have hSum :
        halmosOffDiag M N (halmosComp M N w) +
            Mᗮ.orthogonalProjectionOnto (N.starProjection ((halmosOffDiag M N w : Mᗮ) : H)) =
          halmosOffDiag M N w := by
      change Mᗮ.orthogonalProjectionOnto (N.starProjection ((halmosComp M N w : M) : H)) +
          Mᗮ.orthogonalProjectionOnto (N.starProjection ((halmosOffDiag M N w : Mᗮ) : H)) =
        Mᗮ.orthogonalProjectionOnto (N.starProjection (w : H))
      rw [← map_add, ← map_add, ← hSplit, hN2]
    have hSub :
        Mᗮ.orthogonalProjectionOnto (N.starProjection ((halmosOffDiag M N w : Mᗮ) : H)) =
          halmosOffDiag M N w - halmosOffDiag M N (halmosComp M N w) :=
      eq_sub_of_add_eq' hSum
    have hComm1 :
        (halmosC M N * halmosS M N) * halmosComp M N =
          halmosComp M N * (halmosC M N * halmosS M N) := by
      rw [← halmosC_mul_self M N]
      calc
        (halmosC M N * halmosS M N) * (halmosC M N * halmosC M N)
            = halmosC M N * (halmosS M N * halmosC M N) * halmosC M N := by simp only [mul_assoc]
        _ = halmosC M N * (halmosC M N * halmosS M N) * halmosC M N := by
              rw [← halmosC_mul_halmosS_comm M N]
        _ = (halmosC M N * halmosC M N) * (halmosS M N * halmosC M N) := by simp only [mul_assoc]
        _ = (halmosC M N * halmosC M N) * (halmosC M N * halmosS M N) := by
              rw [halmosC_mul_halmosS_comm M N]
    have hComm2 :
        (halmosS M N * halmosS M N) * (halmosC M N * halmosS M N) =
          (halmosC M N * halmosS M N) * (halmosS M N * halmosS M N) := by
      rw [halmosS_mul_self M N, sub_mul, mul_sub, one_mul, mul_one, hComm1]
    rw [hSub, ← halmosOrthoEquiv_apply_CS hGen w, ← halmosOrthoEquiv_apply_CS hGen (halmosComp M N w),
      ← map_sub]
    congr 1
    have hAct :
        (halmosC M N * halmosS M N) w - (halmosC M N * halmosS M N) (halmosComp M N w) =
          ((halmosC M N * halmosS M N) * (1 - halmosComp M N)) w := by
      change (halmosC M N * halmosS M N) w - (halmosC M N * halmosS M N) (halmosComp M N w) =
        (halmosC M N * halmosS M N) ((1 - halmosComp M N) w)
      rw [sub_apply, one_apply_eq_self, map_sub]
    rw [hAct, ← halmosS_mul_self M N, ← hComm2]
    rfl
  refine hDense.induction ?_ (isClosed_eq ?_ ?_) y
  · rintro _ ⟨w, rfl⟩
    exact hOnCS w
  · exact Mᗮ.orthogonalProjectionOnto.continuous.comp
      (N.starProjection.continuous.comp ((Submodule.subtypeL Mᗮ).continuous.comp
        (halmosOrthoEquiv hGen).continuous))
  · exact (halmosOrthoEquiv hGen).continuous.comp (halmosS M N * halmosS M N).continuous

/-- **Halmos Two-Subspaces Block-Matrix Theorem:**
Under `halmosEquiv`, `N.starProjection` acts as the `2 × 2` block matrix
`[[C², CS], [CS, S²]]` on `M ⊕₂ M`. -/
theorem halmosEquiv_starProjection_right (x y : M) :
    halmosEquiv hGen (N.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y)))) =
      WithLp.toLp 2
        ((halmosC M N * halmosC M N) x + (halmosC M N * halmosS M N) y,
         (halmosC M N * halmosS M N) x + (halmosS M N * halmosS M N) y) := by
  rw [halmosEquiv_symm_apply, map_add]
  refine prodL2_ext' ?_ ?_
  · change M.orthogonalProjectionOnto
      (N.starProjection (x : H) + N.starProjection ((halmosOrthoEquiv hGen y : Mᗮ) : H)) = _
    rw [map_add]
    have h1 : M.orthogonalProjectionOnto (N.starProjection (x : H)) = (halmosC M N * halmosC M N) x := by
      rw [halmosC_mul_self M N]
      rfl
    rw [h1, comp_proj_ortho_eq_CS hGen y]
  · change (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto
      (N.starProjection (x : H) + N.starProjection ((halmosOrthoEquiv hGen y : Mᗮ) : H))) = _
    rw [map_add, map_add]
    have h1 :
        (halmosOrthoEquiv hGen).symm (Mᗮ.orthogonalProjectionOnto (N.starProjection (x : H))) =
          (halmosC M N * halmosS M N) x :=
      halmosOrthoEquiv_symm_offDiag hGen x
    have h2 :
        (halmosOrthoEquiv hGen).symm
            (Mᗮ.orthogonalProjectionOnto (N.starProjection ((halmosOrthoEquiv hGen y : Mᗮ) : H))) =
          (halmosS M N * halmosS M N) y := by
      rw [ortho_proj_ortho_eq_SS hGen y, LinearIsometryEquiv.symm_apply_apply]
    rw [h1, h2]

/-- **Halmos Block Form of the Two-Projection Anticommuting Operator `A = P_M + P_N - 1`:**
acts as `[[C², CS], [CS, -C²]]` (`S² - 1 = -C²`) on `M ⊕₂ M`. -/
theorem halmosEquiv_twoProjA (x y : M) :
    halmosEquiv hGen
        ((M.starProjection + N.starProjection - 1) ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y)))) =
      WithLp.toLp 2
        ((halmosC M N * halmosC M N) x + (halmosC M N * halmosS M N) y,
         (halmosC M N * halmosS M N) x - (halmosC M N * halmosC M N) y) := by
  have hOp :
      (M.starProjection + N.starProjection - 1) ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) =
        M.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) +
          N.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) -
          (halmosEquiv hGen).symm (WithLp.toLp 2 (x, y)) := by
    simp [sub_apply, add_apply]
  rw [hOp, map_sub, map_add, halmosEquiv_starProjection_left hGen x y,
    halmosEquiv_starProjection_right hGen x y, LinearIsometryEquiv.apply_symm_apply]
  refine prodL2_ext' ?_ ?_
  · simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.fst_add]
    abel
  · simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Prod.snd_sub, Prod.snd_add]
    have hS : halmosS M N * halmosS M N - 1 = -(halmosC M N * halmosC M N) := by
      have hSq := halmosC_sq_add_halmosS_sq M N
      calc halmosS M N * halmosS M N - 1
          = halmosS M N * halmosS M N - (halmosC M N * halmosC M N + halmosS M N * halmosS M N) := by
              rw [hSq]
        _ = -(halmosC M N * halmosC M N) := by abel
    have hSy := congrArg (fun F => F y) hS
    change (halmosS M N * halmosS M N) y - y = -((halmosC M N * halmosC M N) y) at hSy
    calc
      (0 : M) + ((halmosC M N * halmosS M N) x + (halmosS M N * halmosS M N) y) - y
          = (halmosC M N * halmosS M N) x + ((halmosS M N * halmosS M N) y - y) := by abel
      _ = (halmosC M N * halmosS M N) x - (halmosC M N * halmosC M N) y := by
            rw [hSy, sub_eq_add_neg]

/-- **Halmos Block Form of the Two-Projection Anticommuting Operator `B = P_M - P_N`:**
acts as `[[S², -CS], [-CS, -S²]]` (`1 - C² = S²`) on `M ⊕₂ M`. -/
theorem halmosEquiv_twoProjB (x y : M) :
    halmosEquiv hGen
        ((M.starProjection - N.starProjection) ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y)))) =
      WithLp.toLp 2
        ((halmosS M N * halmosS M N) x - (halmosC M N * halmosS M N) y,
         -(halmosC M N * halmosS M N) x - (halmosS M N * halmosS M N) y) := by
  have hOp :
      (M.starProjection - N.starProjection) ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) =
        M.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) -
          N.starProjection ((halmosEquiv hGen).symm (WithLp.toLp 2 (x, y))) := by
    simp [sub_apply]
  rw [hOp, map_sub, halmosEquiv_starProjection_left hGen x y,
    halmosEquiv_starProjection_right hGen x y]
  refine prodL2_ext' ?_ ?_
  · simp only [WithLp.ofLp_sub, Prod.fst_sub]
    have hCx : x - (halmosC M N * halmosC M N) x = (halmosS M N * halmosS M N) x := by
      have hSq := congrArg (fun F => F x) (halmosC_sq_add_halmosS_sq M N)
      change (halmosC M N * halmosC M N) x + (halmosS M N * halmosS M N) x = x at hSq
      exact (eq_sub_of_add_eq' hSq).symm
    calc
      x - ((halmosC M N * halmosC M N) x + (halmosC M N * halmosS M N) y)
          = (x - (halmosC M N * halmosC M N) x) - (halmosC M N * halmosS M N) y := by abel
      _ = (halmosS M N * halmosS M N) x - (halmosC M N * halmosS M N) y := by rw [hCx]
  · simp only [WithLp.ofLp_sub, Prod.snd_sub]
    abel

end GenericPositionMaps

end HalmosGenericUnitary

end InfoGeometry.Analysis.HalmosTwoSubspaces
